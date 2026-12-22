import PaperAlignment.ShapeJumpCollect
import PaperAlignment.ShapeJumpWeights
import Critical.TangentSlotPulseActive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpSpecificFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpSpecificSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpSpecificBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}

open Cubic.Warm
local notation "load₀" => Tangent.Match.ShapeSolve.Sensor.rows (shapeSensor d.room d.fit d.small (upperValue d))
variable {c' price : ℝ}

def shapePulseCost (q : Plan β) (o : ℕ) (A χ c c' γ L : ℝ) :=
  ∀ {l : ℕ}, (l:ℝ) ≤ q.setup.loss.K*A →
    let F := Real.exp (offsetGain χ/8*A)
    c*A ≤ γ*A^2 ∧ c'*A ≤ γ*A^2 ∧
    (pulseLinePrice q l F F+11*L^2)*A^o ≤ strip χ A/2

theorem shapePulseCostEventually (q : Plan β) (o : ℕ) {χ γ : ℝ} (hχ : 0 < χ) (hγ : 0 < γ)
    (c c' L : ℝ)  :
    ∀ᶠ A in atTop, shapePulseCost q o A χ c c' γ L := by
  let δ := offsetGain χ/8
  let T := 8+q.setup.loss.K*(pulseConst/β)*q.setup.M
  let V := T+11*L^2
  have hd : 0 < δ := div_pos (offset_pos hχ) (by norm_num)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((o+1:ℕ):ℝ) (2*δ)
    (by positivity)).const_mul V
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (c/γ),
    eventually_ge_atTop (c'/γ),he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with A ha hc hc' he l hl F
  have hf : 1 ≤ F := Real.one_le_exp_iff.mpr (mul_nonneg hd.le (zero_le_one.trans ha))
  have h₁ (x : ℝ) (hx : x/γ ≤ A) : x*A ≤ γ*A^2 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hx) (zero_le_one.trans ha)]
  refine ⟨h₁ c hc,h₁ c' hc',?_⟩
  have hcost : pulseLinePrice q l F F ≤ T*F^2*A := by
    have hp := q.setup.nonneg
    have hb := pulse_const_nonneg
    have hβ := q.beta
    have hf' : F ≤ F^2*A := (le_self_pow₀ hf (by norm_num : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) ha)
    calc
      _ ≤ 8*(F^2*A)+(q.setup.loss.K*A)*(pulseConst/β)*q.setup.M*F*F := by
        unfold pulseLinePrice
        gcongr
      _ = _ := by unfold T; ring
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at he
  have hl' : 11*L^2 ≤ 11*L^2*F^2*A := by
    have hu : 1 ≤ F^2 := one_le_pow₀ hf
    exact (le_mul_of_one_le_right (by positivity) hu).trans (le_mul_of_one_le_right (by positivity) ha)
  calc
    _ ≤ (T*F^2*A+11*L^2*F^2*A)*A^o := by gcongr
    _ = V*A^(o+1)*F^2 := by unfold V; rw [pow_succ A o];ring
    _ ≤ 1/2*Real.exp (2*δ*A)*F^2 := by gcongr
    _ = _ := by
      change 1/2*Real.exp (2*δ*A)*Real.exp (δ*A)^2 = _
      rw [sq,mul_assoc (1/2:ℝ),← Real.exp_add,← Real.exp_add,
        show 2*δ*A+(δ*A+δ*A) = offsetGain χ/2*A by unfold δ;ring]
      unfold strip
      ring

theorem shapePulseSpecific (hs : d.DecisionSignals)
    (hsafe : d.SafeCost) (hcert : d.Certified) (hw : w ∈ Plate β J A) (hr : d.ShapeRetention)
    (h : Regime C N θ) (hj : j < endIndex)
    (hi : i < (F₀.pinned rₛ).grid.k) (he : i < level (F₀.pinned rₛ) N θ j)
    (hk : k ≤ j) (hb : StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j o i k)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 12 ≤ A) (hM : |M| ≤ A) (hn : (j:ℝ) ≤ A)
    (hA : Price A (4*(o+2)+3) 16)
    (p : PT) (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg ((h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)) z x A L γ)
    (hV : Move.Full d X 128 H c)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hx : forward (r₀) w.2.1.2.1 X ≠ 0)
    (hd : ∀ a, k ≤ a → a < j → (load₀).D a X ≤ A^o*H)
    (hU : ∀ z, ‖(h₀).jointRate (π₀) i z‖ ≤ Real.exp (c'*A))
    (hE : d.PulsePrices price (offsetGain χ/8))
    (hv : Move.Full d X 256 H c) (hprice : 0 ≤ price)
    (hwide : c ≤ price+16)
    (hK : shapePulseCost q (pausePower o) A χ c c' γ L) (hχ : 0 < χ)
    (E : Set (ℕ → Ω)) :
    let a := (h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
    let hπ := (pause_le (F₀.pinned rₛ) N θ (j+1) i).trans hj
    let V := Move.changeResponse d X (hk.trans hj.le) hπ i
    Capped ((ν₀).restrict (d.shapeSlotSafe (j+1) E)) 128 (pulseChange a 0 V p)
      (strip χ A * H/2/((F₀.pinned rₛ).grid.t (i+1))^3) := by
  intro a hπ V
  have hp₁ : k ≤ pause (F₀.pinned rₛ) N θ (j+1) i := by
    refine le_of_not_gt fun h' => ?_
    exact (not_le.mpr (d.pause_after hj h h'.le (Nat.lt_succ_of_le hk))) hb.2.2.1
  have hp₂ : pause (F₀.pinned rₛ) N θ (j+1) i ≤ j :=
    le_of_not_gt fun h' => (not_le.mpr he) (pause_before h')
  have hτ : (F₀.pinned rₛ).grid.logPoint (i+1) ≤ -A/100 :=
    ((F₀.pinned rₛ).grid.logPoint_mono he).trans
      (((F₀.pinned rₛ).scheduled d.fit d.small hj.le).arc.1.trans (d.radius_upper hj.le))
  have he' : d.shapeSlotSafe (j+1) E ⊆ (h₀).safe i := by
    exact fun _ hz => Shot.later_safe (h₀)
      (he.le.trans (d.level_le hj (Nat.le_succ j) h)) hz.1
  have hY := Move.charged_hits d hr hsafe hπ hw ((Nat.cast_le.mpr hp₂).trans hn)
    hcert hM hA hX hx (fun a ha ha' => hd a ha (ha'.trans_le hp₂)) p.2
  have htime : a.S = (F₀.pinned rₛ).grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-(F₀.pinned rₛ).grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]
  have hg := d.pulse_radii h hπ hp₁ hw ((Nat.cast_le.mpr hp₂).trans hn) hi.le hφ hm hdep ha
    (S:=a.S) ((F₀.pinned rₛ).grid.onArc hi.le ((F₀.pinned rₛ).grid.arc_right i)).before (htime.trans_le hb.2.2.2.2)
  have h₁ : 1 ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith : 1 ≤ A)
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  obtain ⟨T,hm',heT,ha'⟩ := hE hi.le ((F₀.pinned rₛ).grid.arc_right i) hτ
  let F := Real.exp (offsetGain χ/8*A)
  have hc : 1 ≤ F := Real.one_le_exp_iff.mpr (mul_nonneg
    (div_nonneg (offset_pos hχ).le (by norm_num)) (F₀.pinned rₛ).pos.le)
  have hfee : 0 ≤ pulseLinePrice q i F F := by
    have hβ := q.beta
    have hM := q.setup.nonneg
    have hP := pulse_const_nonneg
    unfold pulseLinePrice
    positivity
  have hZ : ∀ᵐ z ∂(ν₀).restrict ((h₀).safe i), z ∉ T →
      ‖d.pulseLine a i z p‖ ≤ pulseLinePrice q i F F/a.S^3 := by
    filter_upwards [ha'] with z hz he'
    obtain ⟨_,hR,hE,hC⟩ := hz he'
    exact d.pulse_line_bound a p z hE hi.le (Nat.floor_le (F₀.pinned rₛ).pos.le) h₁
      ((F₀.pinned rₛ).grid.onArc hi.le ((F₀.pinned rₛ).grid.arc_right i)).before ((h₀).observation_time hi.le ((F₀.pinned rₛ).grid.arc_right i))
      hc (zero_le_one.trans hc) hC hR
  obtain ⟨hc₁,hc₂,hT⟩ := hK ((Nat.cast_le.mpr hi.le).trans (F₀.pinned rₛ).grid.count)
  have hh := Move.pulse_limited d hs
    (sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2) m B)
    hπ X hp₁ hi ((F₀.pinned rₛ).grid.arc_right i) h₁ p hg hγ hL hp
    hY hV hU hm' heT hfee hZ hv hprice hwide
    ((balancing_norm (F₀.pinned rₛ).pos.le hx).trans hX) hc₁ hc₂ hH
  rw [←htime]
  refine (hh.mono_measure (Measure.restrict_mono he' le_rfl)).mono
    (div_le_div_of_nonneg_right ?_ (pow_nonneg a.positive.le _))
  exact (mul_le_mul_of_nonneg_right hT hH).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
