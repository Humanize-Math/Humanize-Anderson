import Critical.TransitBoardThermal
import Critical.TransitBoardScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBoardSurveyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

namespace FlatBoard

theorem fixed_coupling (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (A₀)) (hb : β/2 ≤ 1) (hm : D₀/(A₀) ≤ 1/128)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    |2*(w₀).2.1.2.1*(v₀).2.1| ≤ (1600*(cost₀))/(A₀) := by
  have hn := scale_pos (j+1)
  have he := (coupling_gain e d hb hm ht).1
  have ha : Secant.weight (A₀) (firstChange (j+1) w y) (secondChange w y) =
      (cost₀)*(A₀) := by
    rw [Secant.weight,naturalSize,add_mul,div_mul_cancel₀ _ hn.ne']
    ring
  rw [ha,sq,← mul_assoc,← mul_assoc (1600:ℝ)] at he
  exact (le_div_iff₀ hn).mpr (le_of_mul_le_mul_right he hn)

def RecordedData {θ S : ℝ} (b : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S)
  (r : Regime C (A₀) θ) (hg : 0 < (w₀).2.1.2.1)
  (hq : (w₀).2.1.2.1^2 * (A₀) ≤ 64)
   (L : ℝ) : Prop :=
  let d₁ := b.tape r hg hq
  let X₁ := fixedColumn d₁.start (w₀).2.1.2.1 (v₀)
  let U₁ := 1601*(L*(cost₀))
  let H₁ := b.recordedHeight r hg hq X₁ U₁
  1 ≤ (w₀).2.1.2.1 * Real.sqrt (A₀) ∧
  0 ≤ (H₁) ∧
  ‖(v₀).2.2‖ ≤ (cost₀) ∧
  |(v₀).1| * (d₁).start^2 ≤ H₁ ∧
  |2*(w₀).2.1.2.1*(v₀).2.1| ≤ (H₁)/(A₀) ∧
  ‖((0,(v₀),0):Input)‖ ≤ Real.exp (4*(A₀))*(H₁) ∧
  ∀ i ≤ b.grid.part.count, (d₁).depth i (X₁) ≤ ENNReal.ofReal (H₁)

theorem recorded_data {θ S : ℝ} (b : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S)
  (r : Regime C (A₀) θ) (hg : 0 < (w₀).2.1.2.1)
  (hq : (w₀).2.1.2.1^2 * (A₀) ≤ 64)
   (path : g.LevelPath J R T w y a u f) (ht : t ∈ Ioo (0:ℝ) 1)
    (e : Ends (β/2) D₀ (j+1) w y) (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (hl : 1 ≤ L) : b.RecordedData r hg hq L := by
  let d₁ := b.tape r hg hq
  let X₁ := fixedColumn d₁.start (w₀).2.1.2.1 (v₀)
  let U₁ := 1601*(L*(cost₀))
  let H₁ := b.recordedHeight r hg hq X₁ U₁
  have h₀ := scale_pos (j+1)
  have he := (naturalSize_bound (w:=w) (y:=y) r.ready.large).1
  have ht' := (path.safe t (Ioo_subset_Icc_self ht)).strength.1
  have hh := b.recorded_large r hg hq (X₁) (U₁)
  change (U₁) + |-(v₀).1*(d₁).start^2| ≤ H₁ at hh
  have hu : 0 ≤ U₁ := by
    have := zero_lt_one.trans_le hl
    unfold U₁
    positivity
  have hz : (U₁) ≤ H₁ := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  have hb : β/2 ≤ 1 := by linarith only [q.short]
  refine ⟨one_le_two.trans (Real.two_le_pi.trans ht'),hu.trans hz,
    le_add_of_nonneg_right (div_nonneg (abs_nonneg _) h₀.le),?_,?_,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d₁.start)] at hh
    exact (le_add_of_nonneg_left hu).trans hh
  · refine (fixed_coupling (f:=f) e d hb hm ht).trans (div_le_div_of_nonneg_right
      (le_trans ?_ hz) h₀.le)
    unfold U₁
    linarith only [le_mul_of_one_le_left he hl,he]
  · exact stationary_norm h₀.le (d₁).length hl he (stationary_gain e d hb hm ht f) hh
  exact b.recorded_depth r hg hq (X₁) hu

/-- The three row tests required at the fixed cutoff. No raw fourth
order estimate is used past the initial face. -/
def RecordedRows {θ S : ℝ} (b : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S)
  (r : Regime C (A₀) θ) (hg : 0 < (w₀).2.1.2.1)
  (hq : (w₀).2.1.2.1^2 * (A₀) ≤ 64)
   (L V : ℝ) : Prop :=
  let d := b.tape r hg hq
  let X := fixedColumn d.start (w₀).2.1.2.1 (v₀)
  let H := b.recordedHeight r hg hq X (1601*(L*(cost₀)))
  (∀ i < b.grid.part.count, d.RecordedStep i X H) ∧
  (∀ i ≤ b.grid.part.count, ‖b.terminalRows.z i X‖ ≤ 1601*(L*(cost₀)) + d.plan.slack H) ∧
  (∀ i < b.grid.part.count, |b.terminalRows.b i X| ≤ V/(A₀)*H)

def RecordedJump {θ S : ℝ} (b : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S)
  (r : Regime C (A₀) θ) (hg : 0 < (w₀).2.1.2.1)
  (hq : (w₀).2.1.2.1^2 * (A₀) ≤ 64)
   (L : ℝ) : Prop :=
  let d := b.tape r hg hq
  let X := fixedColumn d.start (w₀).2.1.2.1 (v₀)
  let H := b.recordedHeight r hg hq X (1601*(L*(cost₀)))
  ∀ i, g.terminalCut ≤ i → i < g.grid.k → g.grid.logPoint (i+1) = (t₀) →
    RightSlope (fun s => g.jumpAt i (levelState j w y f s)) t ((d.plan.slack H/2)/2)



theorem RecordedRows.survey {θ S : ℝ} {b : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S}
  {r : Regime C (A₀) θ} {hg : 0 < (w₀).2.1.2.1}
  {hq : (w₀).2.1.2.1^2 * (A₀) ≤ 64}

    (hw : b.RecordedRows r hg hq L V) (hj : b.RecordedJump r hg hq L)
    (h₁ : 1 ≤ (w₀).2.1.2.1 * Real.sqrt (A₀))
    (hK : 1 ≤ K) (hk : K ≤ C)
    (hl : 1 ≤ L) (hp : 400*C*(2400*R+1024/(β/2)^2) ≤ 1601*L)
    (hv : 100*C*V ≤ (A₀)^(1/4:ℝ))
    (hc : Tangent.Reading.charge ≤ C)
    (hs : Tangent.Reading.charge*(w₀).2.1.2.1 ≤ (A₀)^(-1/8:ℝ)/2) :
    SurveyAt h K C R L := by
  let d := b.tape r hg hq
  let X := fixedColumn d.start (w₀).2.1.2.1 (v₀)
  let H := b.recordedHeight r hg hq X (1601*(L*(cost₀)))
  obtain ⟨hstep,hz,hb⟩ := hw
  have hh : 0 ≤ H := by
    have hu := (naturalSize_bound (w:=w) (y:=y) d.large).1
    have hp := zero_lt_one.trans_le hl
    exact le_trans (by positivity) (b.recorded_large r hg hq X (1601*(L*(cost₀))))
  have hC := hK.trans hk
  refine ⟨_,_,_,d,d.heatBill,hC,le_rfl,hp,hk,b.times r hg hq,
    d.heat_begins (b.begins r hg hq d.cubic d.projected),
    fun i _ => d.heat_fourth_nonneg i X,?_,hz,?_,hj⟩
  · intro i hi
    exact (hstep i hi).stationary hi hC hc hs hh rfl
  · intro i hi
    exact b.recorded_covariance r hg hq hC h₁ hh hv (hb i hi)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
