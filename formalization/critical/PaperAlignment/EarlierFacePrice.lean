import PaperAlignment.EarlierFaceBoth

/-! The quiet part of a physical jump, retaining the square-law exponent after the crude moment estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFacePriceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def faceLegRate (β : ℝ) := (8*(β+1+1)+1)/β

def facePrice (q : Plan β) :=
  (2*Reading.pulseCost/β + earlierC q)*earlierC q * faceLegRate β * 2 + 2*(earlierC q)^2

theorem face_price_nn (q : Plan β) : 0 ≤ facePrice q := by
  have hc : 0 < earlierC q := (Room.compact_pulse q).choose_spec.choose_spec.1
  have := Reading.pulseCost_nn
  have := q.beta
  unfold facePrice faceLegRate
  positivity

theorem face_leg_bound (hY : 1 ≤ Y) (hz : 0 ≤ Z) (ht : b.S ≤ 1) (hv : ‖b.b.V z‖ ≤ Y)
    (hu : ‖U‖ ≤ Z) (hV : ‖kinetic v‖ ≤ Z) :
    earlierLegFee b z v U ≤ faceLegRate β * Y * Z := by
  have hβ := b.pos
  have hY₀ := zero_le_one.trans hY
  have hp := b.positive
  have hn : β + ‖b.b.V z‖*b.S + 1 ≤ (β+1+1)*Y := by
    linarith only [(mul_le_of_le_one_right (norm_nonneg (b.b.V z)) ht).trans hv,
      le_mul_of_one_le_right hβ.le hY,hY]
  have hh : b.S*‖U‖ ≤ Y*Z := mul_le_mul (ht.trans hY) hu (norm_nonneg _) hY₀
  refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 8)) hV (norm_nonneg _) (by positivity)) hh)
    hβ.le).trans_eq ?_
  unfold faceLegRate
  ring

theorem face_price_bound (q : Plan β) (hY : 1 ≤ Y) (hz : 0 ≤ Z) (hr : 0 < r)
    (ht : b.S ≤ 1) (ht' : a.S ≤ 1) (hv : ‖b.b.V z‖ ≤ Y) (hw : ‖a.b.V z‖ ≤ Y)
    (hu : ‖U‖ ≤ Z) (hT : ‖T‖ ≤ Z) (hV : ‖kinetic v‖ ≤ Z) :
    earlierBill (earlierC q) β a.S (earlierLegFee b z v U)
      (earlierGain r (A^2*r) (earlierDecay q) (b.b.V z-a.b.V z) 0)
      (earlierGain r (A^2*r) (earlierDecay q) (U-T) 0) ≤
      (facePrice q*Y^2*Real.exp (-(earlierDecay q*(A^2/10)))) * Z := by
  have hβ := b.pos
  have hY₀ := zero_le_one.trans hY
  have hp := b.positive
  have hc : 0 < earlierC q := (Room.compact_pulse q).choose_spec.choose_spec.1
  have hL : 0 ≤ faceLegRate β := by unfold faceLegRate; positivity
  have hp' := Reading.pulseCost_nn
  have hF := face_leg_bound hY hz ht hv hu hV
  have hm := (norm_sub_le _ _).trans (add_le_add hv hw)
  have he := (norm_sub_le _ _).trans (add_le_add hu hT)
  have hs : 1 ≤ Y^2 := one_le_pow₀ hY
  unfold earlierBill earlierGain
  rw [mul_div_cancel_right₀ _ hr.ne',mul_zero,add_zero,add_zero]
  let c := Real.exp (-(earlierDecay q*(A^2/10)))
  have hc₀ : 0 ≤ c := (Real.exp_pos _).le
  have hF₀ : 0 ≤ earlierLegFee b z v U := by unfold earlierLegFee; positivity
  refine (mul_le_of_le_one_left (by positivity) ht').trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hF (by positivity))
    (mul_le_mul_of_nonneg_right hm hc₀) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hc₀) (sq_nonneg _))).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity : 0 ≤ Z+Z) hs) hc₀) (sq_nonneg (earlierC q))
  refine (add_le_add le_rfl h₃).trans_eq ?_
  unfold facePrice c
  ring

variable {D : Set (ℕ → Ω)} {H c : ℝ}

def faceQuietRate (q : Plan β) (A c : ℝ) :=
  facePrice q * (Real.exp (8*A))^2 * Real.exp (-(earlierDecay q*(A^2/10))) * (5*Real.exp (c*A))

theorem face_high (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (h : Regime C N θ) (hl : (ind i) ≤ j) (hs : Alarm.Thermal.Slender (fz)) (p : PT)
    (hd : dist p.1 p.2 ≤ A^2*(fr)/240)
    (ha : s.Account (Real.exp (2*A))) (hh : d.Higher X 256 H c)
    (hD : MeasurableSet D)
    (he : ∀ z ∈ D, z ∈ (h₀).safe (j+1) ∧ (h₀).Quiet (j+1) 0 p.1 z) :
    Bound ν₀ 256 (D.indicator (d.faceEntry hi X hj p)) (faceQuietRate q A c * H) := by
  let L := Real.exp (c*A)*H
  let V := forward (r₀) w.2.1.2.1 X
  have hL : 0 ≤ L := (norm_nonneg _).trans hh.1
  have hv : ‖kinetic V.2.1‖ ≤ L :=
    (norm_snd_le V.2.1.2).trans ((norm_snd_le V.2.1).trans
      ((norm_fst_le V.2).trans ((norm_snd_le V).trans hh.1)))
  have hb (l : ℕ) (hl : l ≤ s.grid.k) : Capped ν₀ 256 (d.driver hi X l) (L+L) :=
    (hh.2.1 l hl).sub (hh.2.2 hi l hl) (by decide)
  obtain ⟨U,hU,hU'⟩ := hb j hj.le
  obtain ⟨T,hT,hT'⟩ := hb (j+1) hj
  have h₁ : Bound ν₀ 256 (fun _ => L) L := Bound.constant (Real.norm_of_nonneg hL).le
  have h₂ := (h₁.add hU (by decide)).add hT (by decide)
  let Y := Real.exp (8*A)
  let G := facePrice q * Y^2 * Real.exp (-(earlierDecay q*(A^2/10)))
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg (face_price_nn q) (sq_nonneg _)) (Real.exp_pos _).le
  have hm : AEStronglyMeasurable (d.faceEntry hi X hj p) ν₀ :=
    (d.rowEntry_measured_global hi X hj (s.grid.arc_left (j+1)) p).sub
      (d.rowEntry_measured_global hi X hj.le (s.grid.arc_right j) p)
  refine (h₂.weighted hG (hm.indicator hD) ?_).mono (le_of_eq ?_)
  · filter_upwards [hU',hT',d.face_quiet_difference X hi hj h hl hs p hd] with z h₃ h₄ h₅
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz]
      have hY : 1 ≤ Y := Real.one_le_exp_iff.mpr (by linarith only [s.pos])
      have hw : q.setup.potential/s.startTime ≤ Y := ha.spread.trans_eq (by
        unfold Y; rw [←Real.exp_nat_mul]; push_cast; congr 1; ring)
      have hU₀ := (norm_nonneg _).trans h₃
      have hT₀ := (norm_nonneg _).trans h₄
      have hZ : 0 ≤ L+U z+T z := by positivity
      rw [Real.norm_of_nonneg hZ]
      let a := (h₀).contact hj.le (s.grid.arc_right j)
      let b := (h₀).contact hj (s.grid.arc_left (j+1))
      have ht : a.S ≤ 1 := by
        change RealAxis.HeatSymbol.time (-(fz)) ≤ 1
        rw [RealAxis.HeatSymbol.time,neg_neg]
        exact pow_le_one₀ (Real.exp_pos _).le hs.1
      have hV : ‖a.b.V z‖ ≤ Y := ((h₀).bounded hj.le (restore W z)).trans hw
      have hW : ‖b.b.V z‖ ≤ Y := ((h₀).bounded hj (restore W z)).trans hw
      exact (h₅ (he z hz).1 (he z hz).2).trans
        (face_price_bound (A:=A) (b:=b) (v:=V.2.1) q hY hZ (Real.sqrt_pos.mpr (s.grid.pos _))
          ht ht hW hV (h₄.trans (by linarith only [hL,hU₀]))
          (h₃.trans (by linarith only [hL,hT₀])) (hv.trans (by linarith only [hT₀,hU₀])))
    rw [Set.indicator_of_not_mem hz,norm_zero]
    exact mul_nonneg hG (norm_nonneg _)
  unfold G Y faceQuietRate L
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
end