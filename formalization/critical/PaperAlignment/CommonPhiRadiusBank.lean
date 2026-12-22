import PaperAlignment.CommonPhiPriorBanks

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiRadiusBankFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiRadiusBankFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiRadiusBankFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow


namespace Frame
variable {δ g J α v : ℝ} {K : ℕ → ℝ} {a : ℕ → Frame δ g K}
  {l : Direct.List} {E : ℕ → ℕ → ℝ} {ha : 0 < α}
  {e : EuclideanRealL2}
variable {B H : ℝ} (K : ℕ → ℝ)

/-- For a fixed kinetic threshold, all sufficiently extensive banks
exclude local rays with energy below that threshold. -/
theorem bank_cost (hb : 0 ≤ B) (d : Direct.List) (hd : 0 < δ)
    (hJ : 1 ≤ J) (hH : 0 ≤ H) (hδ : J*(8*δ*(2*H+1)) < 1) (C : ℝ) :
    ∃ n : ℕ, ∀ b ≥ n, ∀ a : Frame δ g K, (n:ℝ) ≤ a.w.L →
    a.w.width ≤ B * Real.sqrt a.w.t → a.w.width ≤ a.w.radius →
    a.w.probes = (bank hb d b).tests (Real.sqrt a.w.t) →
    scoreAt a.w a.p.y ≤ 2*H →
      C < a.w.t * free_energy a.p.low.u := by
  by_contra hf
  push_neg at hf
  choose r hr a hl hw hi ht hs hx using hf
  have hp := tendsto_atTop_mono hl tendsto_natCast_atTop_atTop
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  obtain ⟨ρ,e,hρ,h⟩ := extract (p := fun n => (a n).p) hp hw (fun n => (a n).real)
  have he : expanding hb d (fun n => (a n).w) := expanding_of_tests hb d hr' ht
  have hd' : Defeat (b := fun n => window (a n).w) hb d (fun n => ray (a n).p) H :=
    ⟨hd,hw,hi,fun _ => rfl,fun n => lower (a n).gap,
     fun n => (score_eq (a n).w (a n).p.y).le.trans (hs n),he⟩
  obtain ⟨hv,hu,hv'⟩ := weight_bounds hd hH hJ hδ
  have hh : 0 < 1-weight δ H J := by linarith only [hu]
  refine (hd'.sub hρ).exclude h ?_ (div_nonneg (zero_le_one.trans hJ) hh.le) hH hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hh,one_mul]
  have hu' := (h.unit (C:=C) (.of_forall fun i => hx (ρ i)))
  rw [hu',one_pow,mul_one]
  exact (sub_le_self _ hv.le).trans hJ

end Frame
end Shadow
end Critical.Shield.Alarm.Selection
