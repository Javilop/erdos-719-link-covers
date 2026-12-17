"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "Sauer.Links.nine_transfer",
    "Sauer.Links.Bad.ten",
    "Sauer.Links.Bad.extend_ten",
    "Sauer.Links.Bad.heavy_price",
    "Sauer.Links.Bad.six_books",
    "Sauer.Links.Bad.bill19",
    "Sauer.Links.Bad.small_order",
    "Sauer.Links.Bad.total13",
    "Sauer.Links.in_near",
    "Sauer.Links.near_apart",
    "Sauer.Links.loss",
    "Sauer.Links.forbid",
    "Sauer.Links.Bad.rigid",
    "Sauer.Links.NoLinkReduction.weak",
    "Sauer.Links.NoReduction.lower",
    "Sauer.Links.Tile.order_iff",
    "Sauer.Links.Tile.out_iff",
    "Sauer.Links.Tile.card_row",
    "Sauer.Links.Tile.far_apart",
    "Sauer.Links.Tile.sound",
    "Sauer.Links.blocksTwelve_spec",
    "Sauer.Links.blocksThirteen_spec",
    "Sauer.Links.set_perm",
    "Sauer.Links.hits_eq",
    "Sauer.Links.total_hits",
    "Sauer.Links.average_pack",
    "Sauer.Links.cap_by_blocks",
    "Sauer.Links.upper12",
    "Sauer.Links.upper13",
    "Sauer.Links.link_card_sum",
    "Sauer.Links.one_price",
    "Sauer.Links.cone_price",
    "Sauer.Links.grow",
    "Sauer.Links.link_diff",
    "Sauer.Links.rich_of_ten",
    "Sauer.Links.triple_split",
    "Sauer.Links.pair_bisect",
    "Sauer.Links.nine_pays_ten",
    "Sauer.Links.mem_shadow",
    "Sauer.Links.uniform_shadow",
    "Sauer.Links.point_link",
    "Sauer.Links.seen_link",
    "Sauer.Links.shadow_links",
    "Sauer.Links.shadow_order",
    "Sauer.Links.degree_eq",
    "Sauer.Links.shadow_cut",
    "Sauer.Small.Good.nup_eq",
    "Sauer.Small.Good.max_preimage",
    "Sauer.Small.Good.residual",
    "Sauer.Small.Good.support",
    "Sauer.Links.Bad.expensive",
    "Sauer.Links.Expensive.move",
    "Sauer.Links.Expensive.high",
    "Sauer.Links.Dense.order",
    "Sauer.Links.Dense.table",
    "Sauer.Links.Dense.cuts",
    "Sauer.Links.sum_degrees",
    "Sauer.Links.Dense.ordinary",
    "Sauer.Links.Dense.large",
    "Sauer.Links.dense_sub",
    "Sauer.Links.Expensive.base",
    "Sauer.Links.Expensive.extra",
    "Sauer.Links.Expensive.floor",
    "Sauer.Links.Bad.impossible12",
    "Sauer.Links.Bad.impossible13",
    "Sauer.Links.through_nineteen",
    "Sauer.Links.final_four_bound",
    "Sauer.Links.nineteen_local_cover",
    "Sauer.Links.erdos_719_local_nineteen",
    "Sauer.Links.erdos_719_nineteen",
    "Sauer.Links.with_local_nineteen",
    "Sauer.Links.with_nineteen",
    "Sauer.Links.one_loose",
    "Sauer.Links.single_payment",
    "Sauer.Links.single_bonus",
    "Sauer.Links.discount_sub",
    "Sauer.Links.fat_info",
    "Sauer.Links.broad",
    "Sauer.Links.stacked",
    "Sauer.Links.nondiscount",
    "Sauer.Links.bill_count",
    "Sauer.Links.discounted_price",
    "Sauer.Links.bills",
    "Sauer.Links.discount_count",
    "Sauer.Links.row_net",
    "Sauer.Links.total_bill",
    "Sauer.Links.Bad.five_books",
    "Sauer.Links.Bad.without_rows",
    "Sauer.Links.Bad.nine",
    "Sauer.Links.Bad.project",
    "Sauer.Links.Bad.project_price",
    "Sauer.Links.Bad.bill_upper",
    "Sauer.Links.Bad.little",
    "Sauer.Links.through_sixteen",
    "Sauer.Links.eight_transfer",
    "Sauer.Links.new_four_bound",
    "Sauer.Links.new_local_cover",
    "Sauer.Links.erdos_719_local_sixteen",
    "Sauer.Links.erdos_719_sixteen",
    "Sauer.Links.with_local_sixteen",
    "Sauer.Links.with_sixteen",
    "Sauer.Links.is_alt",
    "Sauer.Links.in_block",
    "Sauer.Links.block_size",
    "Sauer.Links.private_swap",
    "Sauer.Links.top_point",
    "Sauer.Links.top_count",
    "Sauer.Links.spine",
    "Sauer.Links.spine_inj",
    "Sauer.Links.Place.law",
    "Sauer.Links.Place.impossible",
    "Sauer.Links.Place.augment",
    "Sauer.Links.inside_pts",
    "Sauer.Links.assign",
    "Sauer.Links.from_renamed",
    "Sauer.Links.on_renamed",
    "Sauer.Links.pull_cover",
    "Sauer.Links.ten_transfer",
    "Sauer.Links.paid_transfer",
    "Sauer.Links.erdos_719_at_most_eight_extra",
    "Sauer.Links.best_exists",
    "Sauer.Links.shift_exists",
    "Sauer.Links.Shift.priv",
    "Sauer.Links.Shift.exchange",
    "Sauer.Links.Shift.gains",
    "Sauer.Links.Shift.step",
    "Sauer.Links.Shift.simple",
    "Sauer.Links.on_eight_extra",
    "Sauer.Links.with_local_condition",
    "Sauer.Links.with_fourteen",
    "Sauer.Links.buy_two",
    "Sauer.Links.row_price",
    "Sauer.Links.lemma_six",
    "Sauer.Links.through_fourteen",
    "Sauer.Links.pair_unique",
    "Sauer.Links.three_impossible",
    "Sauer.Links.survivors",
    "Sauer.Small.at_residue",
    "Sauer.Small.cone_size",
    "Sauer.Small.cone_pack",
    "Sauer.Small.cone_apart",
    "Sauer.Small.cone_cover",
    "Sauer.Links.Failure.bridge",
    "Sauer.Links.Failure.connected_size",
    "Sauer.in_contact",
    "Sauer.long_contact",
    "Sauer.Pays.mono",
    "Sauer.mem_overlap",
    "Sauer.simplex",
    "Sauer.after_cover",
    "Sauer.partition_of_packing",
    "Sauer.erdos_719_of_cover",
    "Sauer.Small.Apart.disjoint",
    "Sauer.Small.Apart.mono",
    "Sauer.Small.Apart.combine",
    "Sauer.Small.pack_glue",
    "Sauer.Small.Paid.combine",
    "Sauer.Small.FourBound.components",
    "Sauer.Links.link_count",
    "Sauer.Links.degree_sum",
    "Sauer.Links.block_count",
    "Sauer.Links.tau_nil",
    "Sauer.Links.tau_card",
    "Sauer.Links.top_cost",
    "Sauer.Links.row_sums",
    "Sauer.Links.finite_triples",
    "Sauer.Links.seven_transfer",
    "Sauer.Links.four_bound",
    "Sauer.Links.local_cover",
    "Sauer.Links.erdos_719_local",
    "Sauer.Links.erdos_719_fourteen",
    "Sauer.Links.erdos_719_eleven",
    "Sauer.Links.Path2.cross",
    "Sauer.Links.Path2.core",
    "Sauer.Links.Path2.tip",
    "Sauer.Links.Path2.out",
    "Sauer.Links.Path2.into",
    "Sauer.Links.Path2.exclusive",
    "Sauer.Links.Path2.clash",
    "Sauer.Links.ChoiceLaw.sub",
    "Sauer.Links.Two.another",
    "Sauer.Links.escape",
    "Sauer.Links.Answer.extend",
    "Sauer.Links.single_answer",
    "Sauer.Links.near_iff",
    "Sauer.Links.near_sub",
    "Sauer.Links.Failure.neighbourhood",
    "Sauer.Links.Failure.one",
    "Sauer.Links.Failure.two_tips",
    "Sauer.Links.Mixed.sub",
    "Sauer.Links.Mixed.down",
    "Sauer.Links.Mixed.by_order",
    "Sauer.Links.Mixed.by_packing",
    "Sauer.Links.by_components",
    "Sauer.Links.mixed_transfer",
    "Sauer.Links.corollary",
    "Sauer.Links.of_order",
    "Sauer.Links.naming",
    "Sauer.Links.Move.rev",
    "Sauer.Links.Move.mem",
    "Sauer.Links.Move.expand",
    "Sauer.Links.Move.share",
    "Sauer.Links.Move.agree",
    "Sauer.Links.Move.equal",
    "Sauer.Links.max_nup",
    "Sauer.Links.nup_ge",
    "Sauer.Links.nup_mono",
    "Sauer.Links.nup_bound",
    "Sauer.Links.tau_le",
    "Sauer.Links.tau_witness",
    "Sauer.Links.paid_iff",
    "Sauer.Links.tau_mono",
    "Sauer.Links.tau_join",
    "Sauer.Links.greedy",
    "Sauer.Links.Bad.large",
    "Sauer.Links.glue_max",
    "Sauer.Links.Bad.at_point",
    "Sauer.Links.Bad.needs",
    "Sauer.Links.Bad.high",
    "Sauer.Small.at_link",
    "Sauer.Small.at_link_size",
    "Sauer.Small.Local.restrict",
    "Sauer.Small.Local.base",
    "Sauer.Small.Local.down",
    "Sauer.Small.Local.of_small",
    "Sauer.Small.paid_empty",
    "Sauer.Small.pass_link",
    "Sauer.Small.ordered_transfer",
    "Sauer.Small.erdos_719_local",
    "Sauer.Small.erdos_719_eight",
    "Sauer.Touch.symm",
    "Sauer.self_touch",
    "Sauer.Touch.unique",
    "Sauer.Touch.keep",
    "Sauer.Touch.side",
    "Sauer.vanish",
    "Sauer.touching_face",
    "Sauer.Touch.common",
    "Sauer.pack_exists",
    "Sauer.Packed.add",
    "Sauer.MaximalSize.hit",
    "Sauer.Private.eq",
    "Sauer.Private.clear",
    "Sauer.Private.meet",
    "Sauer.marked",
    "Sauer.mark_sub",
    "Sauer.Private.share",
    "Sauer.Private.unique",
    "Sauer.Small.pair_cover",
    "Sauer.Small.mem_pending",
    "Sauer.Links.Bad.save",
    "Sauer.Links.Bad.pin",
    "Sauer.Links.Bad.extract",
    "Sauer.Links.beyond_one",
    "Sauer.Links.Bad.impossible",
    "Sauer.Links.using_economy",
    "Sauer.Links.Place.row",
    "Sauer.Links.Place.names",
    "Sauer.Links.Place.four",
    "Sauer.Links.Place.shape",
    "Sauer.Links.Place.adjacent",
    "Sauer.Links.Place.other",
    "Sauer.Links.Place.conflict",
    "Sauer.Links.arrives",
    "Sauer.Links.arrival_sz",
    "Sauer.Links.lower_touch",
    "Sauer.Links.raise_touch",
    "Sauer.Links.link_packed",
    "Sauer.Links.link_sub",
    "Sauer.Links.arrival_bound",
    "Sauer.Links.face_card",
    "Sauer.Links.face_buys",
    "Sauer.Links.arrival_price",
    "Sauer.Links.arrival_private",
    "Sauer.Links.multi_insert",
    "Sauer.Links.multi_alt",
    "Sauer.Links.exchange_multi",
    "Sauer.Links.Shift.reversal",
    "Sauer.Links.Shift.preserve",
    "Sauer.Links.Reach.best",
    "Sauer.Links.Reach.multi",
    "Sauer.Links.not_loose",
    "Sauer.Links.Reach.original",
    "Sauer.Small.Good.sub",
    "Sauer.Small.Good.size",
    "Sauer.Small.Good.lift_subset",
    "Sauer.Small.Good.row_eq",
    "Sauer.Small.Good.family",
    "Sauer.Small.Good.row_count",
    "Sauer.Small.Good.inter",
    "Sauer.Small.Good.diff",
    "Sauer.Small.Good.contacts",
    "Sauer.Small.Good.pack",
    "Sauer.Small.Good.uniform",
    "Sauer.Small.take_image",
    "Sauer.Links.multi_at",
    "Sauer.Links.Shift.row_for",
    "Sauer.Links.Shift.both",
    "Sauer.Links.Shift.repeated",
    "Sauer.Links.private_form",
    "Sauer.Links.buy_four",
    "Sauer.Links.buy_top",
    "Sauer.Links.buy_spine",
    "Sauer.Links.three_answer",
    "Sauer.Links.choose_menus",
    "Sauer.Links.including_quiet",
    "Sauer.Links.on_trail",
    "Sauer.Links.has_stayed",
    "Sauer.Links.from_loose",
    "Sauer.Links.stay_erase",
    "Sauer.Links.stay_size",
    "Sauer.Links.stay_cover",
    "Sauer.Links.spanning",
    "Sauer.Links.support_bound",
    "Sauer.Links.gather",
    "Sauer.Links.arrivals_by_row",
    "Sauer.Links.first_sum",
    "Sauer.Links.second_sum",
    "Sauer.Links.Selected.rev",
    "Sauer.Links.select",
    "Sauer.Links.alone",
    "Sauer.Links.point_iff",
    "Sauer.Links.pts_mono",
    "Sauer.Links.link_strict",
    "Sauer.Links.proper_residue",
    "Sauer.Links.combine_cost",
    "Sauer.Links.one_step",
    "Sauer.Links.on_points",
}

def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "Bridge.lean").read_text()
    scope = "∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), "
    one = r" \(ten : TenCheck\)"
    both = one + r" \(seven : SevenCheck\)"
    eight = one + r" \(eight : EightCheck\)"
    nine = r" \(nine : NineCheck\) \(graph : LinkGraphCheck\) \(cut : CutGraphCheck\)"
    for name, assumption in (
        ("with_local_nineteen" + nine, "Mixed r 19 11 (simplices H r)"),
        ("with_nineteen" + nine, "(∀ M ⊆ simplices H r, Packed M → M.card ≤ 19)"),
        ("with_local_sixteen" + eight, "Mixed r 16 11 (simplices H r)"),
        ("with_sixteen" + eight, "(∀ M ⊆ simplices H r, Packed M → M.card ≤ 16)"),
        ("on_eight_extra" + one, "n ≤ r+8"),
        ("with_local_condition" + both, "Mixed r 14 11 (simplices H r)"),
        ("with_fourteen" + both, "(∀ M ⊆ simplices H r, Packed M → M.card ≤ 14)"),
    ):
        require(statement(source, name) == scope + assumption + " →" + body,
                "Unexpected hypotheses or conclusion in " + name)
    print(f"Five definitions and the restricted #719 conclusions match Formal Conjectures at {rev}.")
    print("The order bound uses TenCheck. Fourteen and sixteen use TenCheck and SevenCheck or EightCheck. Nineteen uses NineCheck, LinkGraphCheck and CutGraphCheck.")

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            require(not line.strip(), "Unparsed axiom report: " + line)
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
