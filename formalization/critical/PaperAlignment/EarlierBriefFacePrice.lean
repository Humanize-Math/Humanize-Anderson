import PaperAlignment.PowerLensOuter
import PaperAlignment.EarlierBriefFaces
/-! Change of contact and potential at a fixed clock time, tested at an arbitrary short heat ratio. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance briefFaceSandwichInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
set_option Elab.async false

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}
variable {b : Contact (ℕ → Ω) β}
variable {τ : ℝ} {hτ : 0 < τ}
theorem brief_face_sandwich {T U : Op} (fa : b.a = a.a) (fs : b.s = a.s)
    (hn : ∀ x, shortNormal b hτ x = shortNormal a hτ x) (v : State) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240) (hC : 0 < C)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hV : EarlierOn x R (b.b.V z-a.b.V z) L) (hT : EarlierOn x R (U-T) K)
    (hf : ∀ u, ‖shortNormal a hτ u‖ ≤ C/a.S^2 ∧
          CompactInput (a.G z (shortNormal a hτ u)) u r (C/a.S) δ) :
    ‖Reading.shortReport b.positive hτ (sandwich b z v U) p -
      Reading.shortReport a.positive hτ (sandwich a z v T) p‖ ≤
      earlierBill (lensIncrease β C) β a.S (earlierLegFee b z v U)
        (earlierGain r R δ (b.b.V z-a.b.V z) L) (earlierGain r R δ (U-T) K) := by
  have ha := a.positive
  have hb := a.pos
  have hh := face_marked_change_price a b fa fs z v T U (shortNormal a hτ p.1) (shortNormal a hτ p.2)
    (b.solve z).choose_spec.2 (hf p.1).2.1 (hf p.2).1
    (hV.compact hr hR hx hδ hL (hf p.1).2)
    (hV.compact hr hR hy hδ hL (hf p.2).2)
    (hT.compact hr hR hy hδ hK (hf p.2).2)
  have hp := Reading.pulseCost_nn
  have hc : 0 ≤ C/a.S := (norm_nonneg _).trans (hf p.1).2.1
  have hm := earlier_marked_norm b z v U
  have hS : b.S = a.S := by rw [Contact.S,Contact.S,fs]
  rw [hS] at hh
  rw [lens_report_normal,lens_report_normal,Shot.entry,Shot.entry,hn,hn,hS,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hm (by positivity))) hc))
  let F := earlierLegFee b z v U
  let V := earlierGain r R δ (b.b.V z-a.b.V z) L
  let D := earlierGain r R δ (U-T) K
  have hn : 0 ≤ F := (norm_nonneg _).trans hm
  have hv : 0 ≤ V := by unfold V earlierGain;positivity
  have hd : 0 ≤ D := by unfold D earlierGain;positivity
  have h₀ : C ≤ lensIncrease β C := le_add_of_nonneg_left (by positivity)
  have h₁ : lensIncrease β C ≤ 2*Reading.pulseCost/β+lensIncrease β C :=
    le_add_of_nonneg_left (by positivity)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a.S^3)).trans
    (le_trans (le_of_eq (b := a.S * (lensIncrease β C*C*F*V+C^2*D)) ?_) ?_)
  · unfold lensIncrease F V D earlierGain
    field_simp
    ring
  have hnn := hC.trans_le h₀
  unfold earlierBill
  gcongr

end Critical.Shield.Method.Vary.Gauge.Board
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefFacePriceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)

variable {T U : Op} {a b : Contact (ℕ → Ω) β} {v : State}
    {r Z Y : ℝ} {z : ℕ → Ω} {p : PT}

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
def briefPrice (q : Plan β) :=
  (2*Reading.pulseCost/β + lensCost q hσ uσ)*lensCost q hσ uσ * faceLegRate β * 2 + 2*(lensCost q hσ uσ)^2

theorem brief_price_nn (q : Plan β) : 0 ≤ briefPrice hσ uσ q := by
  have hc : 0 < lensCost q hσ uσ := lensCost_pos hσ uσ q
  have := Reading.pulseCost_nn
  have := q.beta
  unfold briefPrice faceLegRate
  positivity

theorem brief_price_bound (q : Plan β) (hY : 1 ≤ Y) (hz : 0 ≤ Z) (hr : 0 < r)
    (ht : b.S ≤ 1) (ht' : a.S ≤ 1) (hv : ‖b.b.V z‖ ≤ Y) (hw : ‖a.b.V z‖ ≤ Y)
    (hu : ‖U‖ ≤ Z) (hT : ‖T‖ ≤ Z) (hV : ‖kinetic v‖ ≤ Z) :
    earlierBill (lensCost q hσ uσ) β a.S (earlierLegFee b z v U)
      (earlierGain r (A^2*r) (lensDecay q hσ uσ) (b.b.V z-a.b.V z) 0)
      (earlierGain r (A^2*r) (lensDecay q hσ uσ) (U-T) 0) ≤
      (briefPrice hσ uσ q*Y^2*Real.exp (-(lensDecay q hσ uσ*(A^2/10)))) * Z := by
  have hβ := b.pos
  have hY₀ := zero_le_one.trans hY
  have hp := b.positive
  have hc : 0 < lensCost q hσ uσ := lensCost_pos hσ uσ q
  have hL : 0 ≤ faceLegRate β := by unfold faceLegRate; positivity
  have hp' := Reading.pulseCost_nn
  have hF := face_leg_bound hY hz ht hv hu hV
  have hm := (norm_sub_le _ _).trans (add_le_add hv hw)
  have he := (norm_sub_le _ _).trans (add_le_add hu hT)
  have hs : 1 ≤ Y^2 := one_le_pow₀ hY
  unfold earlierBill earlierGain
  rw [mul_div_cancel_right₀ _ hr.ne',mul_zero,add_zero,add_zero]
  let c := Real.exp (-(lensDecay q hσ uσ*(A^2/10)))
  have hc₀ : 0 ≤ c := (Real.exp_pos _).le
  have hF₀ : 0 ≤ earlierLegFee b z v U := by unfold earlierLegFee; positivity
  refine (mul_le_of_le_one_left (by positivity) ht').trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hF (by positivity))
    (mul_le_mul_of_nonneg_right hm hc₀) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hc₀) (sq_nonneg _))).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity : 0 ≤ Z+Z) hs) hc₀) (sq_nonneg (lensCost q hσ uσ))
  refine (add_le_add le_rfl h₃).trans_eq ?_
  unfold briefPrice c
  ring

variable {D : Set (ℕ → Ω)} {H c : ℝ}

def briefQuietRate (q : Plan β) (A c : ℝ) :=
  briefPrice hσ uσ q * (Real.exp (8*A))^2 * Real.exp (-(lensDecay q hσ uσ*(A^2/10))) * (5*Real.exp (c*A))

theorem brief_price_eventually (q : Plan β) (c : ℝ) :
    ∀ᶠ A in atTop, briefQuietRate hσ uσ q A c * A^6 ≤ Real.exp (-2*A) := by
  have hd : 0 < lensDecay q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1
  let G := briefPrice hσ uσ q * 5
  have hG : 0 ≤ G := mul_nonneg (brief_price_nn hσ uσ q) (by norm_num)
  filter_upwards [eventually_ge_atTop G,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (10*(25+c)/lensDecay q hσ uσ)] with A hg ha hu
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hF := mul_le_mul (hg.trans he) (pow_le_pow_left₀ ha he 6) (pow_nonneg ha 6) (Real.exp_pos _).le
  let T := (Real.exp (8*A))^2 * Real.exp (-(lensDecay q hσ uσ*(A^2/10))) * Real.exp (c*A)
  have ht : 0 ≤ T := by unfold T; positivity
  have hh : briefQuietRate hσ uσ q A c * A^6 = (G * A^6)*T := by unfold briefQuietRate G T;ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_right hF ht).trans ?_
  unfold T
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,
    ←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hu) ha]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
