import PaperAlignment.CommonPhiFrame

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiFiniteFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiFiniteFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiFiniteFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow

namespace Frame
variable {δ g B H J α : ℝ} (K : ℕ → ℝ)

/-- A finite family of tests controls all layers of every scale once the
period and the bank size are sufficiently large. No matrix tends to the
identity in this assertion. -/
theorem finite (hb : 0 ≤ B) (d : Direct.List) (hd : 0 < δ) (hg : 0 < g)
    (hJ : 1 ≤ J) (hH : 0 ≤ H) (hδ : J*(8*δ*(2*H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (E : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Frame δ g K, (n:ℝ) ≤ a.w.L →
    a.w.width ≤ B * Real.sqrt a.w.t → a.w.width ≤ a.w.radius →
    a.w.probes = (bank hb d n).tests (Real.sqrt a.w.t) →
    scoreAt a.w a.p.y ≤ 2*H → ∀ c ∈ Icc (0:ℝ) J,
      ∃ i ≤ n, ∃ j ≤ n, j+1 ≤ a.j ∧
        E i j + 1/((n:ℝ)+1) < price (a.earlier j) ha c (l.probe i) := by
  by_contra hf
  obtain ⟨r,hr,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  push_neg at hbad
  choose a hl hw hi ht hs c hc hx using hbad
  have hp := tendsto_atTop_mono hl (tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop)
  obtain ⟨ρ,e,hρ,h⟩ := extract (p := fun n => (a n).p) hp hw (fun n => (a n).real)
  have he : expanding hb d (fun n => (a n).w) := expanding_of_tests hb d hr.tendsto_atTop ht
  have hd' : Defeat (b := fun n => window (a n).w) hb d (fun n => ray (a n).p) H :=
    ⟨hd,hw,hi,fun _ => rfl,fun n => lower (a n).gap,
     fun n => (score_eq (a n).w (a n).p.y).le.trans (hs n),he⟩
  refine (hd'.sub hρ).exclude h ?_ (zero_le_one.trans hJ) hH hδ
  refine norm_bound (a := a ∘ ρ) (u := c ∘ ρ) (ha := ha) (l := l)
    h hd hg hJ (fun n => hc (ρ n)) small ?_
  intro hj i j ε hε
  have hrr := hr.tendsto_atTop.comp hρ.tendsto_atTop
  filter_upwards [hrr.eventually (eventually_ge_atTop i),hrr.eventually (eventually_ge_atTop j),
    hj.eventually (eventually_ge_atTop (j+1)),
    hrr.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε))]
    with n hi hj hu hv
  exact (hx (ρ n) i hi j hj hu).trans (add_le_add_left hv _)

end Frame

end Shadow
end Critical.Shield.Alarm.Selection
