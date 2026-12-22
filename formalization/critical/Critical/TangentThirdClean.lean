import Critical.TangentThirdSizes
import Critical.TangentStartMatter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchThirdCleanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchThirdCleanTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

open Outer.Residual.ThirdLocal
variable {p h} {t : ℝ}

theorem clean_fee (hb : 0 < β) :
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → Scale (root N) (-8201) (allowance β A)⁻¹ := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (allowance_poly hb 1 83)
  filter_upwards [eventually_ge_atTop N₀,eventually_gt_atTop (0:ℝ),
    grows.eventually (eventually_ge_atTop (2:ℝ))] with N hn hn' ht
  intro A hA
  have hp := zero_lt_two.trans_le ht
  refine ⟨ht,by unfold allowance; positivity,?_⟩
  rw [show (-8201:ℤ) = -↑(8201:ℕ) by decide,zpow_neg,zpow_natCast]
  apply (inv_le_inv₀ (by unfold allowance; positivity) (by positivity)).mpr
  have hs := h₀ A (hn.trans hA)
  rw [one_mul] at hs
  refine le_trans ?_ ((pow_le_pow_left₀ hn'.le hA 83).trans hs)
  conv_rhs => rw [← hundred hn',← pow_mul]
  exact pow_le_pow_right₀ (one_le_two.trans ht) (by decide)

theorem Zones.clean (r : p.Zones h C σ) (hu : β ≤ 1/100000000)
    (hv : (ν₀).real (E₀)ᶜ ≤ Real.exp (-100*A)) (hσ : 0 < σ) (hA : 1 ≤ A)
    (ht : Scale t (-8201) (X₀)⁻¹) :
    ThirdLocal.Clean φ (Seed.copy W 0) h.data.i (c₀) h.data.g h.data.c σ t A := by
  intro x
  obtain ⟨E,hm,he,hr⟩ := r.distant x
  have hs := ht.shrink measureReal_nonneg (hv.trans (by
    unfold allowance
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hu r.positive.le,r.positive]))
  have hf := ht.shrink measureReal_nonneg (he.trans
    (pow_le_of_le_one (inv_nonneg.mpr (zero_le_one.trans r.big))
       (inv_le_one_of_one_le₀ r.big) (by decide : (512:ℕ) ≠ 0)))
  refine ⟨(E₀)ᶜ ∪ E,(h.safe_meas p.bound).compl.union hm,((hs.add hf (l:=-8200)
    (by decide) (by decide)).shrink measureReal_nonneg (measureReal_union_le _ _)),?_⟩
  intro z hz f hfx
  have ha : z ∈ h.safe (k₀) := by
    by_contra hb
    exact hz (.inl hb)
  have he₀ := hr z (fun he' => hz (.inr he')) f (hfx.mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hA] : A ≤ A^2) hσ.le)
      (by norm_num)))
  have he : (c₀).b.V z = s.potentialAt (k₀) w z := (h.potential (k₀) z).symm
  have hc : h.data.c = w.2.1.1 := (values h.pos w.2.1 h.inside).1
  rw [Contact.bare,he,h.split_potential (k₀) z (h.safe_good ha).1,h.rough_eq,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,he₀,hc,Room.fresh,massDrift]
  abel

end Shot
end Gauge
end Critical.Shield.Method.Vary
