import Critical.TangentDuoProfile
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRareStockFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}

local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm

open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]

open Shot.Backheat Room

/-- At the microscopic end only finitely many macro-steps contribute, so transfer
with a growing Gaussian moment order yields a polynomial cost at order 256. -/
theorem rare_supply (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (θ : ℝ) :
    ∃ d₀ : ℕ, ∀ M : ℝ, ∀ᶠ A in atTop, ∀ {N C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A θ),
      level s N θ j ≤ l → l < s.grid.k → s.grid.t (l+1) ≤ A^o*s.grid.t 0 →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
    ∀ (_ : Regime C N θ), ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      Even.Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe l)) 256
        (d.supplied X hj.le l) (2*A^d₀*H/s.startTime) := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 1
  let a₀ := o*r+5+((o+1)*5+4)
  let b₀ := o*t+1
  let d₀ := (b₀+38+o+1)*n+a₀
  refine ⟨d₀,?_⟩
  intro M
  filter_upwards [Method.meshes hp q.setup,Room.width_variable W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (2*φ.radius),
    eventually_ge_atTop m.d.φ.radius, eventually_ge_atTop (layers θ o:ℝ),
    eventually_ge_atTop |M|, eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    Even.choose_order, Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (4*basisCharge))]
      with A hm hw hpu hR hφ hψ hJ h₁ h₂ h₃ h₄ hord h₆
  obtain ⟨p,hn',hpa,h₅,h₇⟩ := hord
  intro N C J s w d hP j l hj hl₀ he' hV₀ hs hc h hgu X H hf
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hh := hf.nonneg
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have width := hw (by omega : 0 < 2*p) hpa d.room.self_of_nhds d.room hL
  have hl := d.level_inside h hj
  have hV : s.grid.t (level s N θ j + 1) ≤ A^o * s.grid.t 0 :=
    (s.grid.increasing (Nat.succ_le_succ hl₀) he').trans hV₀
  have hX := hf.cost o
  have hA := s.pos
  have hY : 4*basisCharge * ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (24*A)*(A^((o+1)*5+4)*H) := by
    have hu := hf.velocity
    refine (mul_le_mul h₆ hu (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
      (le_mul_of_one_le_left hh (one_le_pow₀ (by linarith only [s.large]))) hh
      (Real.exp_pos _).le
  have hT := d.origin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := d.earlier_time h hj hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : level s N θ i < s.grid.k := d.level_open (hi.trans hj.le)
  have hv := d.linear_walk hP hφ hψ hj ((Nat.cast_le.mpr hT).trans hJ) hc
    (fun u hu => hpu _ hP.1 hu _) hs hgu hp ((by decide : 128 ≤ 256).trans hn')
    width hX hY (fun i hi => hr (he i hi) (hf i hi).1)
    (fun i hi _ => (hf i hi).2) (fun i hi => ht (he i hi) (hf i hi).1 hR)
    (show j ≤ j+1 by omega) he'.le (ht he' hV₀ hR)
  have hu := linear_growth s (row_growth s h.ready.large d.fit.low h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz : (1+linearTransfer s M N p o b₀)^(j+1)*A^a₀ ≤ A^d₀ := by
    unfold d₀
    rw [pow_add _ _ a₀,pow_mul _ _ n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right
      (linearTransfer_nn s M N p o b₀)) (by unfold n;omega : j+1 ≤ n)).trans ?_
    have hnn := linearTransfer_nn s M N p o b₀
    refine pow_le_pow_left₀ (by positivity) (hu.trans ?_) n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hx : A^(o*r+5)*(A^((o+1)*5+4)*H) ≤ A^d₀*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hh)
    rw [show a₀ = o*r+5+((o+1)*5+4) from rfl, pow_add _ (o*r+5)]
    have hh' := one_le_pow₀ (n:=j+1) (le_add_of_nonneg_right (linearTransfer_nn s M N p o b₀))
    exact le_trans (le_mul_of_one_le_left (by positivity) hh') (le_of_eq (by ring))
  have hb₀ : Even.Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe l)) 256
      (d.U hj.le X l) (A^d₀*H/s.startTime) := by
    obtain ⟨Y,hY',hY''⟩ := hv
    refine (Even.Capped.mono_measure (μ:=ν₀) (p:=256)
      (f:=d.U hj.le X l) ⟨Y,hY'.limit (by omega),hY''⟩ Measure.restrict_le_self).mono ?_
    apply div_le_div_of_nonneg_right _ s.startTime_pos.le
    unfold a₀ at hz
    rw [pow_add _ (o*r+5)] at hz
    simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh
  have hW := d.early_tangent he'.le hgu hp (width.limit (by omega : 256 ≤ 2*p))
    _ hX hY (hr he' hV₀)
  have heq : d.supplied X hj.le l = fun w' =>
      d.room.self_of_nhds.tangentJet l w' (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X) -
        d.U hj.le X l w' := by
    funext w'
    have h₀' (c : ℝ) (T : UnitTorusOperator) : (c:ℂ) • T = c • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    simp only [supplied,correctedJet,h₀']
    rfl
  rw [heq,two_mul,add_mul,add_div]
  exact ((hW.1.mono (div_le_div_of_nonneg_right hx s.startTime_pos.le)).sub hb₀ (by decide))

end Board
end Gauge
end Critical.Shield.Method.Vary

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance annularRareStockProfileSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRareStockProfileBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



/-- Polynomial control on the complete initial interval, with the bounds on the
two operator orders expressed in units of the observation radius. -/
theorem rare_profile (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (θ : ℝ) :
    ∃ o : ℕ, 1 ≤ o ∧ ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A θ), j ≤ pdepth θ 32 →
      l ∈ Set.Icc (level s N θ j) (level s N θ (j+1)) →
    ∀ {t : ℝ}, t ∈ s.grid.arc l → t ≤ Real.log (Tangent.Radii.radius N A θ (j+1)) →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
    ∀ (_ : Regime C N θ), ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      s.grid.t (l+1) ≤ 2*(Real.exp t)^2 ∧
      (∀ y, ‖(d.room.self_of_nhds.stage l).V y‖ ≤ A^o/(Real.exp t)^2) ∧
      H+‖kinetic (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).2.1‖ ≤ A^o*H ∧
      Even.Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe l)) 256
        (d.supplied X hj.le l) (A^o*H/(Real.exp t)^2) := by
  let r := 4*(pdepth θ 32+2)+5
  let b₀ := r+1
  obtain ⟨d₀,h₀'⟩ := rare_supply W φ m hB hp b₀ θ
  let o := (b₀+1)*5+4+1+d₀+b₀+1
  refine ⟨o,by unfold o;omega,?_⟩
  intro M
  obtain ⟨N₀,h₀''⟩ := eventually_atTop.1 (h₀' M)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop q.setup.potential,
    eventually_ge_atTop (Room.startFactor B),eventually_ge_atTop (2:ℝ)]
    with N hn hq' hF ha A C J s w d hw j l hj hj' hl t ht hu hs hc h hw₁ X H hf
  have hn' := d.fit.low
  have hA := s.pos
  have hA' := ha.trans hn'
  have h₁ : 1 ≤ A := by linarith only [hA']
  have ht₀ := s.startTime_pos
  have ht' := Real.exp_pos t
  have hl' := hl.2.trans_lt (d.level_open hj)
  have he := (d.nearFace_range h hj hl.1 hl' ht hu (hF.trans hn')).2
  rw [nearFace,if_pos hj'] at he
  change s.grid.t l ≤ A^r*s.grid.t 0 at he
  have hll : 1+q.setup.g ≤ 2 := by linarith only [q.setup.step,q.setup.small]
  have hlow : s.grid.t l ≤ (Real.exp t)^2 := by
    have hh := (s.grid.onArc hl'.le ht).before
    change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hh
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hh
  have hleft := (s.grid.step l hl').2
  have hframe : (1+q.setup.g)*s.grid.t l ≤ A^b₀ * s.grid.t 0 :=
    (mul_le_mul (hll.trans hA') he (s.grid.pos _).le hA.le).trans_eq (by
      unfold b₀; rw [pow_succ' A r, mul_assoc])
  have hv := hleft.trans hframe
  have ht₁ : (Real.exp t)^2 ≤ A^b₀*s.startTime := by
    have hu' := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    change Real.exp t^2 ≤ Real.exp (s.grid.logPoint (l+1))^2 at hu'
    rw [Mesh.logPoint,min_eq_left hl',Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le] at hu'
    simpa only [s.grid.start] using hu'.trans hv
  have hh := hf.nonneg
  refine ⟨hleft.trans (mul_le_mul hll hlow (s.grid.pos _).le (by norm_num)),?_,?_,?_⟩
  · intro y
    refine ((d.room.self_of_nhds).bounded hl'.le y).trans ?_
    rw [div_le_div_iff₀ ht₀ (by positivity)]
    refine (mul_le_mul (hq'.trans hn') ht₁ (by positivity) hA.le).trans ?_
    rw [←mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by unfold o;omega)) ht₀.le
  · have hX := hf.cost b₀
    have he' : ‖kinetic (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).2.1‖ ≤
        A^((b₀+1)*5+4)*H := by
      refine le_trans ?_ hX
      unfold shortSize
      exact le_add_of_nonneg_left (by positivity)
    have hb' : (b₀+1)*5+4+1 ≤ o := by unfold o;omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hb') hh)
    rw [pow_succ',mul_assoc]
    have hm := le_mul_of_one_le_left hh (one_le_pow₀ (n:=(b₀+1)*5+4) h₁)
    exact (add_le_add hm he').trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right hA' (by positivity)))
  have hb₀ := h₀'' A (hn.trans hn') d hw hj hl.1 hl' hv hs hc h hw₁ hf
  refine hb₀.mono ?_
  rw [div_le_div_iff₀ ht₀ (by positivity)]
  have he' : d₀+b₀+1 ≤ o := by unfold o;omega
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA'
    (pow_nonneg hA.le d₀)) hh) ht₁ (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ he') hh) ht₀.le)
  rw [pow_succ',pow_add]
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary

