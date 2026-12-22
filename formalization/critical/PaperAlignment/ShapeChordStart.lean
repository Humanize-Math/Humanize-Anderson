import PaperAlignment.ShapeChordRestore

/-! Uniform initial conditions on a closed segment. Only the two
endpoint profiles enter the clipping thresholds. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Filter Topology Modes Set
open scoped FixedMass
open TwoLoop.Return.FinitePart Shape
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {h B β : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (i : Cutoff)
local notation "μ" => (normalProduct P : Measure (Ω × ℝ))

theorem endpoint_bound {B₀ : ℝ} (h₀ : 0 ≤ B₀) (hB : B₀ ≤ B) :
    (μ).real (changed φ W B i) ≤ (μ).real (changed φ W B₀ i) := by
  refine measureReal_mono ?_
  intro x hx hxe
  apply hx
  refine (clampedPotential_eq_iff (h₀.trans hB) _).mpr ?_
  intro z
  exact ((clampedPotential_eq_iff h₀ _).mp hxe z).trans
    (div_le_div_of_nonneg_right hB (sq_nonneg _))

theorem segment_start :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ (s : Setup β) (L : ℝ), 0 ≤ L →
    ∃ T : ℝ, ∀ N ≥ T, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      i.strength ≤ 2*Real.pi → ∀ {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1),
      Start (segment φ ψ h hh) W s L B N i := by
  obtain ⟨B₀,h₀,hb⟩ := start_large (β:=β) φ W
  obtain ⟨B₁,h₁,N₁,ha⟩ := rare φ W (by norm_num : (0:ℝ) < 181)
  obtain ⟨B₂,h₂,N₂,hc⟩ := rare ψ W (by norm_num : (0:ℝ) < 181)
  refine ⟨max B₀ (max B₁ B₂),h₀.trans_le (le_max_left _ _),?_⟩
  intro B hB s L hL
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hB
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₄
  obtain ⟨T,ht⟩ := hb B h₃ s L hL
  refine ⟨max T (max 1 (max N₁ N₂)),?_⟩
  intro N hN i hi hu hs h hh
  obtain ⟨ht',hN'⟩ := max_le_iff.mp hN
  obtain ⟨hn,hN''⟩ := max_le_iff.mp hN'
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hN''
  have ha' := ht N ht' i hi hu hs
  refine ⟨hL,ha'.hb,hi,hu,ha'.good,ha'.bottom,ha'.offset,?_⟩
  refine (changed_segment φ ψ W hh i ha'.hb.le).trans ((add_le_add
    ((endpoint_bound φ W i h₁.le h₅).trans (ha i (hu₁.trans hi) hs))
    ((endpoint_bound ψ W i h₂.le h₆).trans (hc i (hu₂.trans hi) hs))).trans ?_)
  rw [← two_mul]
  have he : 2 ≤ Real.exp N := by linarith only [hn,Real.add_one_le_exp N]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hi]

end Critical.Seed
end