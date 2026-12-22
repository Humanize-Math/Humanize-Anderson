import Critical.MeterSensorDirection
import Critical.TangentSlotTail
import Critical.TangentThermalPort
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sensorRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source


variable {γ : ℝ} {hj : j ≤ s.grid.k} {hy : y ∈ s.grid.arc j}


structure Focused (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (γ L : ℝ) : Prop where
  size : ∀ x : UnitTorus, ‖Shot.markedSource (h.contact hj hy) x‖ ≤ Real.exp A^13
  bounded : ∀ z x, let p := h.contact hj hy
    ‖p.G z (Shot.markedSource p x)‖ ≤ Real.exp A^7
  tail : ∀ z x, let p := h.contact hj hy
    ∃ u : UnitTorusDomain, Screen.Supported u (testing (L*A*Real.exp y) x) ∧
      ‖p.G z (Shot.markedSource p x) - (u:H)‖ ≤ Real.exp A^7*Real.exp (-(γ*L*A))

theorem open_focused (q : Plan β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j), Board.ReadySwitch s →
      Alarm.Thermal.Slender y → ∀ {L : ℝ}, 1 ≤ L → h.Focused hj hy γ L := by
  obtain ⟨C,γ,hC,hγ,h₀⟩ := Alarm.marked_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)]
    with A ha Ω _ _ P W φ B m s w h j hj y hy hr' hπ L hL
  let r := Real.exp y
  let p := h.contact hj hy
  have hr : 0 < r := Real.exp_pos _
  have hs : p.S = r^2 := by
    change time (-y) = r^2
    rw [time,neg_neg]
  have ht : 0 < r^2/32 := by positivity
  have hn : r⁻¹^2 ≤ Real.exp A^6 := by
    rw [inv_pow]
    exact (hr'.2.2 h hj hy).start
  have h₁ : C*r⁻¹^4 ≤ Real.exp A^13 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)
      (Real.exp_pos _).le).trans_eq (by ring)
  have h₂ : C*r⁻¹^2 ≤ Real.exp A^7 :=
    (mul_le_mul ha hn (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
  have hf (x) := Shot.markedSource_eq p (hQ := h.cube) rfl hs
    (ht:=ht) (by rw [hs]) x
  have hm (z : ℕ → Ω) :=
    let b := p.medium h.cube z rfl hs
    let hb : Decay.Prepared b.U r heatCost := h.prior_prepared hj hy hr hs z
    h₀ hr hπ.1 hπ.2 ht rfl h.cube b hb
  constructor
  · intro x
    rw [hf]
    exact (hm (fun _ => Classical.arbitrary Ω) x).1.trans h₁
  · intro z x p'
    dsimp only [p']
    rw [hf]
    exact (hm z x).2.1.trans h₂
  · intro z x p'
    dsimp only [p']
    rw [hf]
    obtain ⟨u,hu,hx⟩ := (hm z x).2.2 (L*A) (by have := s.pos;have := zero_lt_one.trans_le hL;positivity)
    exact ⟨u,hu,hx.trans (mul_le_mul h₂ (le_of_eq (congrArg Real.exp (by ring)))
      (Real.exp_pos _).le (by positivity))⟩

open Shot

def leak (A γ : ℝ) := Real.exp A^7*Real.exp (-(γ*A))

/-- Uniform deterministic bounds for the source, the resolvent and its graph norm,
with Dirichlet tails at a fixed multiple of the linear radius. -/
structure RingScale (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (γ L : ℝ) : Prop where
  positive : 0 < (L*A*Real.exp y)
  delay : Real.sqrt (s.grid.t (j+1)) ≤ 2*(L*A*Real.exp y)
  short : 9*(256*(L*A*Real.exp y)) ≤ 1
  large : 1 ≤ Real.exp A^39
  budget : 0 ≤ leak A γ
  unit : leak A γ ≤ 1
  cost : ((L*A*Real.exp y)^2)⁻¹ ≤ Real.exp A^39
  gate : Rings.ringGain ≤ Real.exp A^39
  potential : ∀ z, ‖(h.contact hj hy).b.V z‖ ≤ Real.exp A^39
  green : ∀ z, ‖(h.contact hj hy).G z‖ ≤ Real.exp A^39
  inverse : (h.contact hj hy).S⁻¹ ≤ Real.exp A^39
  side : ∀ z x, SlotSide (h.contact hj hy) z (markedSource (h.contact hj hy) x) x
    ((L*A*Real.exp y)) (Real.exp A^39) (leak A γ)

variable {h}

theorem Focused.ringScale {D : ℝ} (p : h.Focused hj hy γ D) (hD : 1 ≤ D) (hd : D ≤ A) (hi : j < s.grid.k)
    (hy' : y ≤ -A/100) (hr : Board.ReadySwitch s)
    (hβ : 1/β ≤ Real.exp A) (hs : 4608*(A^2*Real.exp (-A/100)) ≤ 1)
    (he : leak A (γ*D) ≤ 1) (hg : Rings.ringGain ≤ Real.exp A) :
    h.RingScale hj hy (γ*D) D := by
  let a := h.contact hj hy
  let L := Real.exp A
  have ha := hr.1
  have h₁ : 1 ≤ A := by linarith only [ha]
  have hp := Real.one_le_exp_iff.mpr s.pos.le
  have hb := hr.2.2 h hj hy
  have ht : a.S⁻¹ ≤ L^6 := by
    change (time (-y))⁻¹ ≤ _
    rw [time,neg_neg]
    exact hb.start
  have hu : Real.sqrt (s.grid.t (j+1)) ≤ 2*Real.exp y := by
    have hh := (s.grid.onArc hj hy).before
    change s.grid.t j ≤ time (-y) at hh
    rw [time,neg_neg] at hh
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (s.grid.step j hi).2.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hh
      (s.grid.pos _).le (by norm_num)
  have he' : Real.exp y ≤ D*A*Real.exp y :=
    le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hD h₁)
  have hm : D*A*Real.exp y ≤ A^2*Real.exp (-A/100) :=
    mul_le_mul ((mul_le_mul_of_nonneg_right hd s.pos.le).trans_eq (sq A).symm)
      (Real.exp_le_exp.mpr hy') (Real.exp_pos _).le (sq_nonneg _)
  have hl : L^13 ≤ L^39 := pow_le_pow_right₀ hp (by decide)
  refine ⟨(Real.exp_pos _).trans_le he',hu.trans (mul_le_mul_of_nonneg_left he' (by norm_num)),
    by linarith only [hm,hs],one_le_pow₀ hp,
    by unfold leak; positivity,he,?_,hg.trans (le_self_pow₀ hp (by decide)),
    fun z => (hb.bare z).trans (pow_le_pow_right₀ hp (by decide)),?_,
    ht.trans (pow_le_pow_right₀ hp (by decide)),?_⟩
  · exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le he' 2)).trans
      (hb.start.trans (pow_le_pow_right₀ hp (by decide)))
  · intro z
    exact (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hj hy) q.beta.le).trans (hβ.trans (le_self_pow₀ hp (by decide))))
  · intro z x
    have h₃ : ‖a.G z (markedSource a x)‖ ≤ L^13 :=
      (p.bounded z x).trans (pow_le_pow_right₀ hp (by decide))
    refine ⟨(p.size x).trans hl,h₃.trans hl,?_,?_⟩
    · have hp' : 12 ≤ L^13 :=
        (show 12 ≤ L by linarith only [hb.large]).trans (le_self_pow₀ hp (by decide))
      simpa only [← pow_mul] using slot_graph a hp'
        ((hb.bare z).trans (pow_le_pow_right₀ hp (by decide)))
        (ht.trans (pow_le_pow_right₀ hp (by decide))) (p.size x) h₃
    · exact p.tail z x

end Room
end Gauge
end Critical.Shield.Method.Vary
