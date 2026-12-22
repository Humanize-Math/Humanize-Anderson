import Critical.TangentThirdPaid

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3DebitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3DebitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


open Shield.Method.Vary.Gauge.Shot (Paid)
open Tangent.Cubic (FiniteSlot)
variable {χ₁ χ₂ : I → I → Ω → ℂ} {Q₀ : Set Ω}

/-- Cost of samples discarded by the stopping rule. -/
def ClipFee (P : ProbabilityMeasure Ω) (Q₀ : Set Ω) (X : Ω → ℂ) (A : ℝ) :=
  Paid P (fun z => ‖Q₀.indicator X z-X z‖^2) (A^2)

theorem ClipFee.minus (h : ClipFee P Q₀ X A) : ClipFee P Q₀ (-X) A := by
  refine Paid.mono h (.of_forall fun z => ?_)
  by_cases hz : z ∈ Q₀ <;> simp [hz]

theorem ClipFee.total (h : ClipFee P Q₀ F B)
    (hx : X =ᵐ[μ] Q₀.indicator F-Y) (hy : Paid P (fun z => ‖Y z-Z z‖^2) (A^2))
    (ha : A ≤ B) (ha' : 0 ≤ A) (hc : 2*B ≤ C) :
    Paid P (fun z => ‖X z-(F-Z) z‖^2) (C^2) := by
  have hb := ha'.trans ha
  have hh : 2*B^2+2*A^2 ≤ C^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc 2)
    linarith only [pow_le_pow_left₀ ha' ha 2]
  refine Paid.raise (Paid.combine (Paid.mul h (by norm_num : (0:ℝ) ≤ 2))
    (hy.mul (by norm_num : (0:ℝ) ≤ 2)) ?_) hh
  filter_upwards [hx] with z hz
  simp only [hz,Pi.sub_apply]
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0 ≤ 2*‖Q₀.indicator F z-F z‖^2),
    abs_of_nonneg (by positivity : 0 ≤ 2*‖Y z-Z z‖^2),sub_sub_sub_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by linarith only [sq_nonneg (‖Q₀.indicator F z-F z‖ - ‖Y z-Z z‖)])

theorem InFourth.integrable (h : InFourth P X) : Integrable X μ := by
  obtain ⟨_,h⟩ := h
  exact h.rms.int

theorem assembled_sub (h : ∀ i j, InFourth P (note U i j))
    (hf : ∀ i j, InFourth P (χ₁ i j)) (hg : ∀ i j, InFourth P (χ₂ i j)) :
    assembled P U (χ₁-χ₂) = assembled P U χ₁-assembled P U χ₂ := by
  ext1 i
  simp only [Pi.sub_apply,assembled]
  rw [(hf 0 0).triple_sub (hg 0 0) (h 0 i) (h i 0),
    (hf 0 i).triple_sub (hg 0 i) (h 0 0) (h i 0),
    (hf i 0).triple_sub (hg i 0) (h 0 0) (h 0 i)]
  abel

theorem price_sub {X Y : I → ℂ} (hx : Price r A X) (hy : Price r B Y) :
    Price r (A+B) (X-Y) := by
  refine ⟨hx.positive,add_nonneg hx.nonnegative hy.nonnegative,fun k => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hx.bound k) (hy.bound k))

theorem debit_price (hb : ∀ i j, FiniteSlot μ (note U i j))
    (hu : ∀ i j, Quart P (note U i j) B)
    (hx : ∀ i j, Integrable (χ i j) μ)
    (hf : ∀ i j, InFourth P (χ₁ i j)) (hg : ∀ i j, InFourth P (χ₂ i j))
    (ha : 0 ≤ A) (hs : 0 < r)
    (h : ∀ i j, Paid P (fun z => ‖χ i j z-(χ₁-χ₂) i j z‖^2) ((A*tollWeight r j)^2))
    (hp : Price r C (assembled P U χ₁)) (hq : Price r D (assembled P U χ₂)) :
    Price r (C+D+18*A*B*B/r) (assembled P U χ) := by
  have h₀ (i j) := ((hf i j).sub (hg i j)).integrable
  have hd := paid_assembled hb hu hx (ν:=χ₁-χ₂) h₀ ha hs h
  rw [assembled_sub (fun i j => (hu i j).finite) hf hg] at hd
  convert (price_sub hp hq).add hd using 1
  abel


end Residual
end Critical.Trajectory.FirstContact.Outer
