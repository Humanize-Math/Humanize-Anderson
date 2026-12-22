import Critical.OriginTouchLines

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchChargeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.RollingNoise.Six

theorem scaled (h : RMS P X A) {r : ℝ} (hr : |r| ≤ B) :
    RMS P (fun z => (r:ℂ)*X z) (B*A) := by
  refine second_of (h.energy.scale ((abs_nonneg _).trans hr)) (measurable_const.mul h.meas)
    (t:=1) (fun z => ?_) zero_lt_one (by rw [one_mul])
  rw [one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

theorem Fee.scaled (h : Fee P w A X) {r : ℝ} (hr : |r| ≤ B) :
    Fee P w (B*A) (fun z => (r:ℂ)*X z) := by
  refine ⟨?_,?_⟩
  · rw [mul_div_assoc]
    exact Touch.scaled h.plain hr
  have he : centeredRead P (fun z => (r:ℂ)*X z) =
      fun z => (r:ℂ)*(centeredRead P X z) := by
    funext z;rw [centeredRead,integral_const_mul,centeredRead,mul_sub]
  rw [he]
  exact Touch.scaled h.centered hr

theorem Fee.added (h : Fee P w A X) (k : Fee P w B Y) :
    Fee P w (A+B) (fun z => X z+Y z) := by
  refine ⟨?_,?_⟩
  · rw [add_div]; exact h.plain.add k.plain
  have he : centeredRead P (fun z => X z+Y z) =
      fun z => centeredRead P X z + centeredRead P Y z := by
    funext z
    rw [centeredRead,integral_add h.plain.int k.plain.int,centeredRead,centeredRead]
    abel
  rw [he]
  exact h.centered.add k.centered

theorem Fee.less (h : Fee P w A X) (k : Fee P w B Y) :
    Fee P w (A+B) (fun z => X z-Y z) := by
  refine ⟨?_,?_⟩
  · rw [add_div]; exact h.plain.sub k.plain
  have he : centeredRead P (fun z => X z-Y z) =
      fun z => centeredRead P X z - centeredRead P Y z := by
    funext z
    rw [centeredRead,integral_sub h.plain.int k.plain.int,centeredRead,centeredRead]
    abel
  rw [he]
  exact h.centered.sub k.centered

theorem Fee.relax (h : Fee P w A X) (ha : A ≤ B) :
    Fee P w B X :=
  ⟨h.plain.weaken (div_le_div_of_nonneg_right ha (sq_nonneg _)),h.centered.weaken ha⟩

theorem Fee.distribute (d : JetSplit φ) (hb : |b/(2*γ^2)| ≤ 1)
    {F : UnitTorusMollifier → Ω → ℂ}
    (h : Fee P w A (F φ)) (k : Fee P w A (F d.up)) (l : Fee P w A (F d.down)) :
    Fee P w ((1+d.a+d.b)*A) (dispatch φ d γ b F) := by
  rw [add_mul,add_mul]
  exact ((h.scaled hb).added (k.scaled (abs_of_pos d.positive).le)).less
    (l.scaled (abs_of_pos d.positive').le)
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

