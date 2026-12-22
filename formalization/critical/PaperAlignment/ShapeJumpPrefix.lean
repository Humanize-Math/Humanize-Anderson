import PaperAlignment.ShapeSolveRelaySupply
import Critical.TangentSlotPulseEntry
import PaperAlignment.ShapeJumpFront
import PaperAlignment.ShapeSolveCharge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance jumpRelayBase : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
open Shot.Backheat Room
local notation "σ₀" => scanScale X

variable {o p' : ℕ}

theorem shape_relay_base (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (τ : ℝ) :
    ∃ d : ℕ, ∀ M : ℝ, ∀ᶠ A in atTop, ∀ {N C J : ℝ}
    {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (board : Board (F.pinned r₀) w N τ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A τ),
      F.grid.t (level (F.pinned r₀) N τ j+1) ≤ A^o * F.grid.t 0 → l < F.grid.k → F.grid.t (l+1) ≤ A^o*F.grid.t 0 →
      board.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A τ, board.Calibrated hi) →
    ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
    ∀ x : Bloc,
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y x
      let H := p.W j*(Readings.size z.size x + peak p
        ((shapeSensor board.room board.fit board.small (upperValue board)).rows.series X))
      ∀ {k : ℕ} (hk : k ≤ j+1),
        Capped ν₀ 256 (fedValue board (hk.trans hj) X l) (A^d*H/(F.pinned r₀).startTime) ∧
        Capped ν₀ 256 (inputJet board.room.self_of_nhds (Tangent.Radii.radius N A τ 0) X l)
          (A^d*H/(F.pinned r₀).startTime) ∧
        ‖kinetic (forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X).2.1‖ ≤ A^d*H := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := shapeGrow (W:=W) q m K
  obtain ⟨t,ht⟩ := shapePrefix (W:=W) q m
  let n := layers τ o + 2
  let a₀ := o*r+5+((o+1)*5+4)
  let b₀ := o*t+1
  let d' := (b₀+38+o+1)*n+a₀
  refine ⟨d',?_⟩
  intro M
  filter_upwards [Method.meshes hp q.setup,shapeEarlyTangent W φ ψ m hB,
    shapeScale W φ ψ m hB, eventually_ge_atTop (responseRate m),
    eventually_ge_atTop (2*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop (layers τ o:ℝ),eventually_ge_atTop |M|,
    eventually_ge_atTop Reading.report_bound.choose,eventually_ge_atTop (3*(4/β^2)),
    eventually_ge_atTop q.setup.potential,Even.choose_order]
      with A hm hw hpu hR hφ hψ hJ h₁ h₂ h₃ h₄ hord
  obtain ⟨p,hn',hpa,h₅,h₇⟩ := hord
  intro N C J F r₀ w board hP j l hj hV he' hV₀ hs hc h hg hq a b Y ha hb' hy x z p' X H k hk
  let s := F.pinned r₀
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hgu : board.room.self_of_nhds.data.g ≤ 1 :=
    (values board.room.self_of_nhds.pos w.2.1 board.room.self_of_nhds.inside).2.1.trans_le
      ((h.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos h.ready.large (by norm_num)))
  have hw' : 0 < 2*p := by omega
  have hl := board.level_inside h hj
  have hX := short_trial board hP hj hl hV h hg hq ha hb' hy x
  change shortSize s (forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X) ≤ A^((o+1)*5+4)*H at hX
  have hA := s.pos
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((shortSize_nn s _).trans hX) (by positivity)
  have hT := board.origin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := board.earlier_time h hj hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : level s N τ i < s.grid.k := board.level_open (hi.trans hj.le)
  have hv := early_walk board hP hφ hψ hj ((Nat.cast_le.mpr hT).trans hJ) hc
    (fun u hu => hpu r₀.property _ hP.1 hu _) hs ((by decide : 128 ≤ 256).trans hn')
    (fun i hi => hw hw' hpa board.room.self_of_nhds hL hgu (he i hi).le hp hX (hr (he i hi) (hf i hi).1)) hX
    (fun i hi _ => (hf i hi).2) (fun i hi => ht (he i hi) (hf i hi).1 hR)
    hk he'.le (ht (s:=s) he' hV₀ hR)
  have hu := linear_growth s (row_growth s h.ready.large board.fit.low h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz : (1+linearTransfer s M N p o b₀)^(k+1)*A^a₀ ≤ A^d' := by
    unfold d'
    rw [pow_add _ _ a₀,pow_mul _ _ n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right
      (linearTransfer_nn s M N p o b₀)) (by unfold n;omega : k+1 ≤ n)).trans ?_
    have hnn := linearTransfer_nn s M N p o b₀
    refine pow_le_pow_left₀ (by positivity) (hu.trans ?_) n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hx : A^(o*r+5)*(A^((o+1)*5+4)*H) ≤ A^d'*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hh)
    rw [show a₀ = o*r+5+((o+1)*5+4) from rfl, pow_add _ (o*r+5)]
    have hh' := one_le_pow₀ (n:=k+1) (le_add_of_nonneg_right (linearTransfer_nn s M N p o b₀))
    exact le_trans (le_mul_of_one_le_left (by positivity) hh') (le_of_eq (by ring))
  refine ⟨?_,?_,?_⟩
  · obtain ⟨Z,hZ,hZ'⟩ := hv
    refine (show Capped ν₀ 256 (fedValue board (hk.trans hj) X l) _ from
      ⟨Z,hZ.limit hn',hZ'⟩).mono ?_
    apply div_le_div_of_nonneg_right _ s.startTime_pos.le
    unfold a₀ at hz
    rw [pow_add _ (o*r+5)] at hz
    simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh
  · obtain ⟨Z,hZ,hZ'⟩ := hw hw' hpa board.room.self_of_nhds hL hgu he'.le hp hX (hr (s:=s) he' hV₀)
    exact ⟨Z,(hZ.limit hn').mono (div_le_div_of_nonneg_right hx s.startTime_pos.le),hZ'⟩
  refine le_trans ?_ (hX.trans ((le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith only [s.large] : 1 ≤ A))).trans hx))
  unfold shortSize
  have := s.startTime_pos
  exact le_add_of_nonneg_left (by positivity)

end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpPrefixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpPrefixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
theorem shapePulseSeedLimit (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j < endIndex)
    (hi : i < level (F₀.pinned rₛ) N θ (j+1)) (hr : j ≤ r) {e₀ : ℕ}
    (ha : seedPulseFactor q B ≤ A) (hl : i < (F₀.pinned rₛ).grid.k) (p : PT) (z : ℕ → Ω) :
    let e := h.geometry d.fit hg hq
    let b := e.budget h.ready
    let H := d.shapeRequest b e.size x X j
    let a := (h₀).contact hl.le ((F₀.pinned rₛ).grid.arc_right i)
    ‖Trajectory.Body.kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ A^e₀*H →
    ‖seedWarm N A θ w X a p z‖ ≤ A^(oldPower (r+e₀))*H/((F₀.pinned rₛ).grid.t (i+1))^3 := by
  intro e b H a hv
  have hs : a.S = (F₀.pinned rₛ).grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-(F₀.pinned rₛ).grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hl]
  have hh : a.S ≤ 1 := hs.trans_le ((F₀.pinned rₛ).grid.unit _ hl)
  have hm : ‖a.b.V z‖ ≤ q.setup.potential/(F₀.pinned rₛ).startTime := (h₀).bounded hl.le (restore W z)
  have he := pulse_propagate N A θ w X a p z hh hm (pulse_norm a hh)
  rw [hs] at he
  let v := forward (r₀) w.2.1.2.1 X
  have hl' : ‖Trajectory.Body.kinetic v.2.1‖ ≤ A^e₀ * H := hv
  have hs' : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hl') (pow_pos (F₀.pinned rₛ).pos _)
  have hp := q.beta
  have hb := (F₀.pinned rₛ).pos
  have he' : (4/β^2*(2*Reading.pulseCost)^2)*8*(β+q.setup.potential/(F₀.pinned rₛ).startTime*(F₀.pinned rₛ).grid.t (i+1)+1) ≤
      A*A^(historyWidth r) := by
    refine (mul_le_mul_of_nonneg_left (d.pulse_microscopic h hj hi hr) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg (F₀.pinned rₛ).pos.le _)
  refine he.trans (div_le_div_of_nonneg_right
    ((mul_le_mul he' hl' (norm_nonneg _) (by positivity)).trans ?_) (pow_nonneg ((F₀.pinned rₛ).grid.pos _).le _))
  rw [←mul_assoc,←pow_succ',←pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
    (by unfold historyWidth oldPower;omega)) hs'

theorem shapeShortPrefixPrice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (r : ℕ) (θ M : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    ∃ e₀ : ℕ, ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} (d : Board (F₀.pinned rₛ) w N θ M),
      w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
      ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let X := Tangent.Match.ShapeSolve.test d₀ a b Y x
      let H := d.shapeRequest d₀ e.size x X j
      ∀ {i : ℕ} (hi : i < (F₀.pinned rₛ).grid.k), i < level (F₀.pinned rₛ) N θ (j+1) → j ≤ r →
      ∀ (p : PT) (E : Set (ℕ → Ω)),
      let y := d.room.self_of_nhds.contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
      let hπ := (pause_le (F₀.pinned rₛ) N θ (j+1) i).trans hj
      ‖Trajectory.Body.kinetic (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).2.1‖ ≤ A^e₀ * H ∧
      Capped ((ν₀).restrict (d.shapeSlotSafe (j+1) E)) 128
        (pulseChange y 0 (totalMotion d hπ X i) p)
        (strip χ A*H/((F₀.pinned rₛ).grid.t (i+1))^3) := by
  obtain ⟨e₀,he₀⟩ := shape_relay_base W φ ψ m hB hp (initialWidth r) θ
  refine ⟨e₀,?_⟩
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((he₀ M).and ((pulse_reserve (initialWidth r) hχ β).and
      (Reset.eventually_poly (show (0:ℝ) < offsetGain χ/4 by exact div_pos (offset_pos hχ) (by norm_num)) e₀ 1)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (Room.startFactor B)]
    with N hn hn' A C J w F₀ rₛ d hw j hj hsafe hc h hg hq a b Y ha hb hY x e d₀ X H
      i hi he hr p E y hπ
  obtain ⟨h₁,h₂,hfee⟩ := h₀' A (hn.trans d.fit.low)
  have ht {i} (hy : i < level (F₀.pinned rₛ) N θ (j+1)) := d.pulse_microscopic_time h hj hr (hn'.trans d.fit.low) hy
  obtain ⟨hf,hu,hv⟩ := h₁ d hw hj (ht (Finset.mem_Ico.mp (d.level_inside h hj)).2) hi
    (ht he) hsafe hc h hg hq ha hb hY x (pause_le (F₀.pinned rₛ) N θ (j+1) i)
  refine ⟨hv,?_⟩
  have hH : 0 ≤ H := rowNeed_nn d d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le hj.le
  have hp : Capped ν₀ 128 (totalMotion d hπ X i)
      (2*Real.exp (offsetGain χ/4*A)*H/(F₀.pinned rₛ).startTime) := by
    obtain ⟨Z,hZ,hz⟩ := hu.add hf (by decide)
    refine (show Capped ν₀ 128 (totalMotion d hπ X i) _ from ⟨Z,hZ.limit (by decide : 128 ≤ 256),hz⟩).mono ?_
    have he₁ : A^e₀ ≤ Real.exp (offsetGain χ/4*A) := by simpa only [mul_one,one_mul] using hfee
    rw [←add_div,←two_mul,←mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he₁ (by norm_num)) hH) (F₀.pinned rₛ).startTime_pos.le
  have htime : y.S = (F₀.pinned rₛ).grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-(F₀.pinned rₛ).grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]
  have htm : y.S ≤ A^(initialWidth r)*(F₀.pinned rₛ).startTime := by
    have hstart : (F₀.pinned rₛ).grid.t 0 = (F₀.pinned rₛ).startTime := (F₀.pinned rₛ).grid.start
    exact htime.trans_le ((ht he).trans_eq (congrArg (fun t : ℝ => A^(initialWidth r)*t) hstart))
  have hpay := origin_pulse_price y (htime.trans_le ((F₀.pinned rₛ).grid.unit _ hi)) p (F₀.pinned rₛ).startTime_pos
    hH htm h₂ (hp.mono_measure (Measure.restrict_le_self (s:=d.shapeSlotSafe (j+1) E)))
  rw [htime] at hpay
  exact hpay


end Board
end Gauge
end Critical.Shield.Method.Vary
end
