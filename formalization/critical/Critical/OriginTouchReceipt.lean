import Critical.OriginTouchBilling

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchReceiptFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchReceiptTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Tangent.Origin

structure Receipt (P : ProbabilityMeasure Ω) (s A : ℝ) (X : Ω → ℂ) : Prop where
  int : Integrable X (P : Measure Ω)
  centered : SquareBound (P : Measure Ω) (centeredRead P X) A
  first : s*(∫ z, ‖X z‖ ∂(P : Measure Ω)) ≤ A

theorem Receipt.weaken (h : Receipt P s A X) (ha : A ≤ B) :
    Receipt P s B X := ⟨h.int,h.centered.relax ha,h.first.trans ha⟩

theorem Receipt.same (h : Receipt P s A X) (he : X =ᵐ[μ] Y) :
    Receipt P s A Y := by
  refine ⟨h.int.congr he,?_,?_⟩
  · have hh : (fun z => ‖centeredRead P X z‖^2) =ᵐ[μ] fun z => ‖centeredRead P Y z‖^2 := by
      filter_upwards [he] with z hz
      rw [centeredRead,centeredRead,hz,integral_congr_ae he]
    exact ⟨h.centered.pos,h.centered.int.congr hh,(integral_congr_ae hh).ge.trans h.centered.bound⟩
  · rw [← integral_congr_ae (show (fun z => ‖X z‖) =ᵐ[μ] (fun z => ‖Y z‖) from
        he.mono (fun _ hz => congrArg norm hz))]
    exact h.first

theorem Receipt.less (h : Receipt P s A X) (k : Receipt P s B Y) (hs : 0 ≤ s) :
    Receipt P s (A+B) (fun z => X z-Y z) := by
  have hh : Integrable (fun z => X z-Y z) μ := h.int.sub k.int
  refine ⟨hh,h.centered.plus k.centered (hh.sub (integrable_const _)) ?_,?_⟩
  · intro z
    simp only [Pi.sub_apply,centeredRead,integral_sub h.int k.int]
    rw [sub_sub_sub_comm]
    exact norm_sub_le _ _
  · refine (mul_le_mul_of_nonneg_left
      (integral_mono hh.norm (h.int.norm.add k.int.norm) (fun z => norm_sub_le _ _)) hs).trans ?_
    simp only [Pi.add_apply,integral_add h.int.norm k.int.norm,mul_add]
    exact add_le_add h.first k.first

theorem Receipt.flip (h : Receipt P s A (fun z => X z-Y z)) :
    Receipt P s A (fun z => Y z-X z) := by
  have he : (fun z => Y z-X z) = fun z => -(X z-Y z) := by
    funext z;rw [neg_sub]
  rw [he]
  refine ⟨h.int.neg,?_,?_⟩
  · have hh : ∀ z, ‖centeredRead P (fun z => -(X z-Y z)) z‖ =
        ‖centeredRead P (fun z => X z-Y z) z‖ := by
      intro z; rw [centeredRead,centeredRead,integral_neg,neg_sub_neg,norm_sub_rev]
    refine ⟨h.centered.pos,?_,?_⟩
    · simp_rw [hh];exact h.centered.int
    · simp_rw [hh];exact h.centered.bound
  · simp_rw [norm_neg];exact h.first

theorem norm_expectation (h : RMS P X A) :
    (∫ z, ‖X z‖ ∂μ) ≤ A := by
  have hc : Modulation.Energy P (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  simpa only [one_mul] using (hc.cross h.energy).2

theorem Fee.receipt (h : Fee P (Real.sqrt s) A X) (hs : 0 < s) : Receipt P s A X := by
  have hc := h.centered
  refine ⟨h.plain.int,⟨hc.pos,hc.energy.int,hc.energy.bound⟩,?_⟩
  have hh := norm_expectation h.plain
  rwa [Real.sq_sqrt hs.le,le_div_iff₀' hs] at hh

theorem Receipt.rms (h : RMS P X A) (hs : 0 ≤ s) (hu : s ≤ 1) :
    Receipt P s (2*A) X := by
  have hc := h.center
  refine ⟨h.int,⟨hc.pos,hc.energy.int,hc.energy.bound⟩,?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_expectation h) hs).trans
    (mul_le_mul_of_nonneg_right (hu.trans one_le_two) h.pos)

theorem Receipt.real {X : Ω → ℝ} (h : modeCost P X A)
    (hx : s*(∫ z, |X z| ∂μ) ≤ A) : Receipt P s A (fun z => (X z:ℂ)) := by
  have hh (z) : ‖centeredRead P (fun z => (X z:ℂ)) z‖ = ‖X z-∫ u,X u ∂μ‖ := by
    rw [centeredRead,integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real]
  refine ⟨h.1.ofReal,⟨h.2.pos,?_,?_⟩,?_⟩
  · simp_rw [hh];exact h.2.int
  · simp_rw [hh];exact h.2.bound
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using hx
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

