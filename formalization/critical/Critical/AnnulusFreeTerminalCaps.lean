import Critical.TangentDuoTurnFirst
import Critical.TangentDuoTurnChain
import Critical.TangentDuoTurnCash
import Critical.TangentDuoPlateChain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinFirstPastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance spinFirstPastSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spinFirstPastBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

variable {p' r : ℕ}
local notation "σ₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "τ" => s.startTime


/-- The walk ending at j+1 is read at the earlier safe level k. -/
theorem spin_initial_entry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), m.Localized ρ 1 K)
    (o : ℕ) {θ : ℝ} (hθ : 0 < θ) (hu : θ ≤ 1/50000) (hβ : β ≤ 1/100000000) :
    ∃ D : ℕ,
    ∀ᶠ A in atTop, ∀ {D₀ : ℝ} {s : Gauge W φ m B A} {w : Input}
    {h : s.Room w} (b : FlatBoard h θ D₀), A ≤ -w.1 → |D₀| ≤ A →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    ‖w.2.1.2.1‖ ≤ 1 → ∀ {X : Column} {H : ℝ}, 0 ≤ H →
      ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (7*A)*H →
      shortSize s (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) ≤ A^9*H →
      ∀ j < b.grid.part.count,
        (∀ i ≤ j, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
        s.grid.t (s.grid.firstFace (b.grid.atTime (j+1))+1) ≤ A^o*s.grid.t 0 →
        ∀ k ≤ j+1, ∀ p : Ends, Even.Capped
          ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime k)))) 256
          (fun z => Reading.report (b.corner k).positive (b.firstMark k (j+1) X z) p) (A^D*H) := by
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 1
  let a₀ := o*r+5+9
  let b₀ := o*t+1
  let d₀ := (b₀+38+o+1)*n+a₀
  refine ⟨4+o+d₀,?_⟩
  filter_upwards [terminal_probes (W:=W) (φ:=φ) (B:=B) m hp,Room.width_variable W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (2*m.d.φ.radius),
    (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1), eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    Even.choose_order, Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4*basisCharge))]
      with A hm hw hpu hR hφ hψ hθ' h₂ h₃ h₄ hord h₆
  obtain ⟨p,hn',hpa,h₅,h₇⟩ := hord
  intro D₀ s w h b hP h₁ hs hgu X H hh hv hX j hj hc hV₀ k hk pt
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP
  have hA := s.pos
  have hY : 4*basisCharge * ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (24*A)*(A^9*H) := by
    refine (mul_le_mul h₆ hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
      (le_mul_of_one_le_left hh (one_le_pow₀ (by linarith only [s.large]))) hh
      (Real.exp_pos _).le
  let l := s.grid.firstFace (b.grid.atTime k)
  obtain ⟨l₀,hl,hlend,_⟩ := b.turn_last_face hj hu hθ'
  have htend := b.panel_bound hβ (j+1)
  have hV : s.grid.t (l₀+1) ≤ A^o*s.grid.t 0 :=
    (s.grid.increasing (show l₀+1 ≤ s.grid.firstFace (b.grid.atTime (j+1))+1 by
      exact hlend.le.trans (Nat.le_succ _)) htend).trans hV₀
  have hT := b.panel_begin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := b.panel_earlier hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : s.grid.firstFace (b.grid.atTime i) ≤ s.grid.firstFace (-β*A) := by
    have hz := b.terminal_levels (hi.trans hj.le)
    change s.grid.firstFace (b.grid.atTime i) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at hz
    rwa [b.grid.last] at hz
  have he' : l < s.grid.k := b.panel_bound hβ k
  have hcut : s.grid.t (l+1) ≤ A^o*s.grid.t 0 :=
    (s.grid.increasing (Nat.succ_le_succ (b.terminal_levels hk)) htend).trans hV₀
  have width := hw (by omega : 0 < 2*p) hpa h b.room hL
  have hq := b.panel_linear_walk (j:=j) hP hφ hψ hθ' (fun i hi => hc i (Nat.le_of_lt_succ hi))
    (fun u hu => hpu h hP hu _) (fun i hi => hs _ (he i hi)) hgu (hm s)
    ((by decide : 128 ≤ 256).trans hn') width hX hY
    (fun i hi => hr (hf i hi).1 (hf i hi).2.1) (fun i hi => (hf i hi).2.2)
    (fun i hi => ht (hf i hi).1 (hf i hi).2.1 hR)
    le_rfl he'.le (ht he' hcut hR)
  have hu := linear_growth s (row_growth s b.grid.fit.positive.le le_rfl h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz : (1+linearTransfer s D₀ A p o b₀)^(j+1+1)*A^a₀ ≤ A^d₀ := by
    unfold d₀
    rw [pow_add _ _ a₀,pow_mul _ _ n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right
      (linearTransfer_nn s D₀ A p o b₀)) (by unfold n;omega : j+1+1 ≤ n)).trans ?_
    have hnn := linearTransfer_nn s D₀ A p o b₀
    refine pow_le_pow_left₀ (by positivity) (hu.trans ?_) n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hx : A^(o*r+5)*(A^9*H) ≤ A^d₀*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hh)
    rw [show a₀ = o*r+5+9 from rfl, pow_add _ (o*r+5)]
    have hh' := one_le_pow₀ (n:=j+1+1) (le_add_of_nonneg_right (linearTransfer_nn s D₀ A p o b₀))
    exact le_trans (le_mul_of_one_le_left (by positivity) hh') (le_of_eq (by ring))
  have hb₀ : Even.Capped ν₀ 256
      (b.terminalValue (j+1) X (b.terminalWalk X (j+1)) l) (A^d₀*H/s.startTime) := by
    obtain ⟨Y,hY',hY''⟩ := hq
    refine Even.Capped.mono ⟨Y,hY'.limit hn',hY''⟩ ?_
    apply div_le_div_of_nonneg_right _ s.startTime_pos.le
    unfold a₀ at hz
    rw [pow_add _ (o*r+5)] at hz
    simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh
  have hW := b.panel_tangent he'.le hgu (hm s) (width.limit hn') _ hX hY (hr he' hcut)
  have hS : (b.corner k).S ≤ A^o*s.startTime := by
    have hu := h.shot_after he' (s.flat_shot b.grid k).arc
    exact (hu.trans hcut).trans_eq (congrArg (fun t => A^o*t) s.grid.start)
  have hk₀ : ‖kinetic (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X).2.1‖ ≤ A^d₀*H := by
    refine le_trans ?_ (hX.trans ((le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith only [s.large]))).trans hx))
    have hτ := s.startTime_pos
    exact le_add_of_nonneg_left (by positivity)
  exact b.initial_report Measure.restrict_le_self X hS hh h₂ h₃ h₄ hk₀
    (hW.1.mono (div_le_div_of_nonneg_right hx s.startTime_pos.le))
    (hb₀.mono_measure Measure.restrict_le_self) pt

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinPastChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard

variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "last" => s.grid.firstFace (-β*A)

local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance spinPastChainSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spinPastChainBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)


local notation "pay" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "vr" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "sold" => b.earlierMark k X (vr) (pay) (rk)



private theorem spin_past_forward (A a g : ℝ) (X : Column) :
    ‖forward a g X‖ ≤ Real.exp (8*A)*Shot.factor A a g X := by
  unfold Shot.factor
  split
  · rename_i h
    rw [h,norm_zero]
    positivity
  rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
  exact le_max_right _ _



omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem spin_pieces_cap {V : (ℕ → Ω) → ℂ} {a f r : ℝ} (ha : 0 ≤ a)
    (hp : GreenPieces W (ν₀) ρ V a f r) : Capped (ν₀) 128 V (a+r) := by
  obtain ⟨F,_,⟨Λ,mΛ,π,Y,R,hY,_,_,h₁,_,hr,he⟩,hF⟩ := hp
  letI : MeasurableSpace Λ := mΛ
  let G (q : (ℕ → Ω) × Λ) := Y q.2 q.1
  have hg : Measurable G := hY.comp measurable_swap
  have hm := (Bound.sections (ρ:=(π : Measure Λ)) (by decide : (128:ℕ) ≠ 0) ha
    hg.aestronglyMeasurable h₁).avg (by decide)
  refine (hm.add hr (by decide)).capped.major ?_
  filter_upwards [he,hF] with z hz hz'
  exact (hz'.trans hz).trans (le_abs_self _)


/- The panel argument also controls earlier rows whenever the last
clock lies inside the same 46-power window. -/
set_option maxHeartbeats 2600000 in
theorem spin_past_caps {u : ℝ} (g : SensorSetup W φ m B K u)
    (hd : DecisionJets W φ m B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hh : 103 < m.H)
    (hβ : β ≤ 1/100000000) (hθ : 0 < θ) (hθ' : θ ≤ 1/5000000000)
    (hn : 0 < n) (ho : 80+2+2*(4*turnSites n)+46 ≤ o) :
    ∃ D : ℕ, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
    {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
    |D₀| ≤ A → CommonDecision h → ‖x.2.1‖ ≤ 1 →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(restartPrice m K + 2)*A)) →
    ∀ {E : Set (ℕ → Ω)} {χ₁ : ℝ}, PanelSurvey h o n u χ₁ (frozenExponent q m.H K+60) E →
    (∀ k ≤ b.grid.part.count,
      h.TerminalPolynomial (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc)
        (s.grid.firstFace (b.grid.atTime k)) (frozenExponent q m.H K)) →
    ∀ {H G : ℝ} {X : Column},
    let v := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
    let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
    ‖v‖ ≤ Real.exp (7*A)*H → a ≤ H → a ≤ G → H ≤ A*G →
    ∀ j < b.grid.part.count,
      (∀ k ≤ j, b.observedDepth k X (s.flat_shot b.grid k) ≤ H) →
      (∀ i ≤ j, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
      A^(o+2)*s.startTime ≤ (Real.exp (b.grid.atTime j))^2 →
      ∀ k ≤ j+1, s.grid.t (s.grid.firstFace (b.grid.atTime (j+1))) ≤ A^46*b.grid.scale k^2 →
      ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime k)))) 128
        (fun z => Reading.report (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).positive
          (b.earlierMark (j+1) X v a (s.flat_shot b.grid k) z) p) (A^(D+1)*G) := by
  let c := frozenExponent q m.H K - 16
  have hc : 45 ≤ c := by
    unfold c
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  obtain ⟨κ,hκ,hscene⟩ := Room.scheduled_aperture q Ω
  obtain ⟨D,hgrowth⟩ := turn_growth θ o (turnSites n)
  refine ⟨D,?_⟩
  obtain ⟨L,γ,hL,hγ,hleg⟩ := Room.warm_legs q
  filter_upwards [hgrowth,hscene,turn_cost hκ (c+6) 30,Board.switch_ready W φ m B,
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(5:ℕ):ℝ) β q.beta).eventually
      (ge_mem_nhds zero_lt_one),
    turn_readings W φ m B hd hβ hθ (hθ'.trans (by norm_num)) (by linarith only [hc] : 20 ≤ c)
      (turnSites n) o (g.plate_window family),
    panel_tight W φ m B g.localized,
    terminal_size W φ m B hnorm (by linarith only [hh]),
    eventual_price (cutRadius o+1) 60,account W φ m B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/θ)),
    (tendsto_id.const_mul_atTop hγ).eventually (eventually_ge_atTop (c+51)),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(12:ℕ):ℝ) 1 zero_lt_one).eventually
      (ge_mem_nhds zero_lt_one),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*L^2)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Reading.report_bound.choose),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose*(4/β^2))),
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (32769:ℝ),eventually_ge_atTop (q.setup.loss.K+1),
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (2*m.d.φ.radius),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (2*Real.pi/β)]
    with A hprice hscene₀ hcost hready hsmall hsamp hwide hsize hgate hacc hlog hlog' hγ' h₁ hL' h₂ h₃ h₄ hB hA hK hφ hm hdep hπ
  intro s x h D₀ b hD hd' h₀ hs hsafe E χ₁ hsurvey henergy H G X v a hv hH hG hAG j hj hobs hp hafter₀
  have ha := s.pos
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have ha' : 0 < a := Shot.factor_pos _ _ _ _
  have hH₀ := ha'.le.trans hH
  have hF : |a| ≤ H := by rwa [abs_of_pos ha']
  have hv₀ : ‖v‖ ≤ Real.exp (8*A)*a := spin_past_forward A _ _ X
  have hw : A ≤ -(-A,x,(0:State)).1 := (neg_neg A).ge
  have hv' : ‖v‖ ≤ Real.exp (7*A)*(Real.exp A*a) := by
    rw [←mul_assoc,←Real.exp_add,show 7*A+A=8*A by ring]
    exact hv₀
  have hF' : |a| ≤ Real.exp A*a := by
    rw [abs_of_pos ha']
    exact le_mul_of_one_le_left ha'.le (Real.one_le_exp_iff.mpr ha.le)
  have hbig := hwide b (mul_pos (Real.exp_pos _) ha').le h₀ (X:=X) hv' hF'
  have hhigh := hsize b (mul_pos (Real.exp_pos _) ha').le h₀ (X:=X) hv' hF'
  have hlow := hsize b hH₀ h₀ (X:=X) hv hF
  have hlast (k : ℕ) (hk : k ≤ b.grid.part.count) :
      s.grid.firstFace (b.grid.atTime k) ≤ s.grid.firstFace (-β*A) := by
    have hh := b.terminal_levels hk
    change _ ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hh
    rwa [b.grid.last] at hh
  have hs₁ := hsafe _ (hlast _ hj)
  have hs₂ : -(restartPrice m K + 2)*A ≤ -256*((c+65)*A) := by
    change -(1024*(frozenExponent q m.H K+64)+2)*A ≤ _
    unfold c
    linarith only [mul_nonneg (frozenExponent_nonneg m K) ha.le,ha]
  have hs' := hs₁.trans (Real.exp_le_exp.mpr hs₂)
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at h₁
  have hB' := hB.trans (le_self_pow₀ ha₁ (by decide : (2:ℕ) ≠ 0))
  have hr : 1 ≤ θ*Real.log A := by rw [mul_comm];exact (div_le_iff₀ hθ).mp hlog'
  have hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A) := by
    have hq : (s.grid.k:ℝ) ≤ q.setup.loss.K*A := s.grid.count
    refine le_trans (b:=A^12) ?_ (h₁.trans (Real.exp_le_exp.mpr (by linarith only [ha])))
    refine le_trans (b:=A^2) ?_ (pow_le_pow_right₀ ha₁ (by decide))
    linarith only [ha₁,hq,mul_le_mul_of_nonneg_right hK ha.le]
  have ht := fun k => (hbig k).1
  have hu₁ := fun k (_ : k ≤ j+1) => (hbig k).2 _ (s.flat_shot b.grid k).bound
  have hread (i : ℕ) (hi : i ≤ j) (t : UnitTorus) :=
    b.terminal_reading_bound (o:=0) (hlow i) (by simpa only [pow_zero,one_mul] using hobs i hi)
      hH₀ hD (hacc s) h₄ (hs _ (hlast _ (hi.trans hj.le))) t

  obtain ⟨l,hl,hlend,_,_⟩ := b.turn_last_face hj (hθ'.trans (by norm_num)) hr
  have hafter : A^o*s.grid.t 0 < s.grid.t (l+1) := by
    have hh := b.turn_half hlend (Nat.le_succ j)
    apply lt_of_not_ge
    intro hle
    rw [← (show s.grid.t 0 = s.startTime from s.grid.start)] at hafter₀
    have h₀ : A^(o+2)*s.grid.t 0 ≤ 2*(A^o*s.grid.t 0) :=
      hafter₀.trans (hh.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
    rw [pow_add,mul_comm (A^o),mul_assoc] at h₀
    exact (not_lt.mpr h₀) (mul_lt_mul_of_pos_right (by nlinarith only [hA] : 2 < A^2)
      (mul_pos (pow_pos ha _) (s.grid.pos 0)))
  rw [Real.rpow_natCast] at hsmall
  have hsub : 28 ≤ A := by linarith only [hA]
  have hleg₀ := fun k => hleg h (s.flat_shot b.grid k).bound
    (s.flat_shot b.grid k).arc (plate_slender q.beta ha hπ (b.grid.interval _).2)
  have he := hsurvey.tail.trans (Real.exp_le_exp.mpr (by unfold c; linarith only [ha] :
    -256*((frozenExponent q m.H K+60+11)*A) ≤ -256*((c+65)*A)))
  have hcomp : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z)
      (s.grid.firstFace (b.grid.atTime (j+1))) n o A :=
    fun z hz i hi => hsurvey.compact z hz i (hi.trans (hlast _ hj))
  have hpoly (k : ℕ) (hk : k ≤ j+1) : h.TerminalPolynomial
      (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc)
      (s.grid.firstFace (b.grid.atTime k)) (c+16) := by
    rw [show c+16 = frozenExponent q m.H K by unfold c; ring]
    exact henergy k (hk.trans hj)
  have hsample := hsamp b hw hd' hj hl hlend hH hv₀ hobs hhigh ht (hs'.trans
      (Real.exp_le_exp.mpr (by linarith only [ha])))
  have hprev := b.turn_stage hd hj hl hlend hsmall hafter hsub hD hβ hw hθ'
    (by linarith only [hlog]) hn ho hB' hφ hm hdep hH hc hgate hr
    (fun i hi => hp _ (Nat.le_of_lt_succ hi)) hread ht hobs hv₀ h₂ hcount (hacc s) h₁ h₃ h₄
    (fun k _ => b.plate_time hlog k) hγ hL hγ' hL' (fun k _ => hleg₀ k)
    (fun k hk => hu₁ k (Nat.le_succ_of_le hk)) hs' hsurvey.measurable he hcomp
    (fun k hk => hpoly k (Nat.le_succ_of_le hk)) (fun k hk => hsample k (Nat.le_succ_of_le hk))
  have hrep (k : ℕ) (hk : k ≤ j+1) (hrel' : s.grid.t (l+1) ≤ A^46*b.grid.scale k^2)
      (p : Ends) :
      GreenPieces W (ν₀) (sensorRadius s l)
        (fun z => Reading.report (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).positive
          (b.earlierMark (j+1) X v a (s.flat_shot b.grid k) z) p)
        (A^D*G) (Real.exp ((frozenExponent q m.H K+1)*A)*G) ((A^36)⁻¹*G) := by
    rw [show frozenExponent q m.H K+1 = c+17 by unfold c;ring]
    refine turn_convert (H:=H) (c:=c) (U:=turnTotal A θ o (turnSites n)) (a:=a)
      le_rfl ?_ ha'
      (zero_le_one.trans (turnTotal_base ha _ _ _)) hG hAG
      hprice.1 hprice.2.1 hprice.2.2.1 hprice.2.2.2
    rcases le_or_gt (dist p.1 p.2) (A^2*b.grid.scale k) with hn₀ | hf
    · exact b.turn_next hd hj hl hlend hsmall hafter hsub hβ hw hθ' (by linarith only [hlog])
        hn ho hB' hφ hm hdep hH hc hgate hr (fun i hi => hp _ (Nat.le_of_lt_succ hi))
        hread ht (hacc s) h₄ hγ hL hγ' hL' (hleg₀ k) (hu₁ k hk) hs' hsurvey.measurable he
        hcomp (hpoly k hk) (hsample k hk) hprev hk hrel' hn₀
    have hlim : 9*(256*(A^2/32769*Real.exp (b.grid.atTime k))) ≤ 1 := by
      have hx := Real.exp_le_exp.mpr (b.grid.interval k).2
      refine le_trans (b:=A^5*Real.exp (-β*A)) ?_ hsmall
      rw [←mul_assoc (256:ℝ),←mul_assoc 9]
      exact mul_le_mul (by linarith only [sq_nonneg A,pow_le_pow_right₀ ha₁ (show 2 ≤ 5 by decide)])
        hx (Real.exp_pos _).le (by positivity)
    have hsp := hscene₀ h (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc
      (hready s) hlim
    rw [show c+6+3=c+9 by ring] at hcost
    exact b.turn_opposite hβ hA hc hH hf (ht (j+1)) hv₀ h₂ hcount (hacc s) h₄
      (b.plate_time hlog k) hs' hk hsp hcost
  intro k hk hk' p
  have hrel' : s.grid.t (l+1) ≤ A^46 * b.grid.scale k^2 := by rw [hlend]; exact hk'
  have hg := ha'.le.trans hG
  refine ((spin_pieces_cap (by positivity) (hrep k hk hrel' p)).mono ?_).mono_measure
    Measure.restrict_le_self
  rw [←add_mul,pow_succ A D]
  apply mul_le_mul_of_nonneg_right _ hg
  have hD₁ : (A^36)⁻¹ ≤ A^D :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ ha₁)).trans (one_le_pow₀ ha₁)
  exact (add_le_add le_rfl hD₁).trans ((mul_two (A^D)).symm.le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hA]) (pow_nonneg ha.le D)))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
