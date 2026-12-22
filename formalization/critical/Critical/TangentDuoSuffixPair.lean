import Critical.TangentDuoSuffixShade
import Critical.TransitArcLoopLaw

noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean





open Pin Return.Difference Quadrature
local notation "G" => Grid 4


theorem raw_basis (hi : Inputs V D a x) (hs : Stationary μ V x) (k : G) :
    ‖rawPair μ V 0 k‖ ≤ Real.exp (Projection.rate k * radiusTime x) *
      ∫ z, ‖tensor (I:=Fin 2) μ V x z‖ := by
  rw [raw_pair hi hs,←pair_mass hi hs,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [norm_mul,twin_read,Projection.read_zero,mul_one,read_norm]

theorem basis_zero (t : ℝ) : Real.exp (Projection.rate 0 * radiusTime t) = 1 := by
  simpa only [Projection.read_zero,norm_one] using (read_norm 0 t (0,0)).symm

end Critical.TwoLoop.Physical.Character

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 710000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



open Tangent.Cubic.Feed (Low meanSize)


open Tangent.Cubic.Warm (shade)
open Tangent.Origin (root)


open TwoLoop.Physical.Character (rawPair raw_basis)
def zeroPairBudget (rates : Contact.Rates) := |rates.L| *(2*Real.pi)^2

theorem zeroPairBudget_nn (rates : Contact.Rates) : 0 ≤ zeroPairBudget rates := by
  unfold zeroPairBudget
  positivity

theorem PeelControl.pair_basis (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, N ≤ a.i.length →
      ObservedRecord W φ q m L B J rates a (a.r.k-1) →
      ∀ j < a.r.k, ∀ t ∈ a.r.arc j, ∀ k,
      ‖rawPair (supply P) (courseField a j t) 0 k‖ ≤
        Real.exp (Projection.rate k * radiusTime t) * (zeroPairBudget rates/N) := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (h 1 one_pos)
  filter_upwards [eventually_ge_atTop Q,eventually_gt_atTop (0:ℝ)] with N hN hn a hl ha j hj t ht k
  have hi : a.r.k - 1 < a.r.k := by omega
  let b : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,a.r.k-1,hi,(a.r.tiles _).label 0,fun j hj => (ha.2.1 j hj).safe⟩
  let r := full b
  have hj' : j ≤ b.j := by change j ≤ a.r.k-1; omega
  have hx := full_arc (b:=b) hj' ht
  have h₂ := ha.2.2
  have hm := (hQ a.i.length (hN.trans hl) a rfl ha.1 j hj.le t ht
    ⟨fun i hi => h₂ i (by omega),fun y hy _ => h₂ j (by omega) y hy,
      (h₂ j (by omega) t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => ha.2.1 i (hi.trans_le hj'))).1.pair
  have ho := ha.1.origin
  have hfield : courseField a j t = r.field j t := track_field r ho hj' hx
  rw [hfield] at hm
  rw [hfield]
  have hr := r.mean_regular ho d.moving hj' hx
  refine (raw_basis hr.input hr.field k).trans (mul_le_mul_of_nonneg_left
    (hm.trans ?_) (Real.exp_pos _).le)
  have hg : 0 ≤ coupling a.i.strength a.i.ε :=
    (div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)).le
  have hc : 0 ≤ |rates.L| *(2*Real.pi*tiny a.i.length^256)^2 := by positivity
  have hh := mul_le_mul (le_abs_self rates.L)
    (pow_le_pow_left₀ hg (corridor_tiny ha.1.corridor) 2) (sq_nonneg _) (abs_nonneg _)
  have hb : rates.L * coupling a.i.strength a.i.ε ^ 2 / 2 ≤
      |rates.L| *(2*Real.pi*tiny a.i.length^256)^2 := by linarith only [hc,hh]
  rw [mul_pow (2*Real.pi),←pow_mul,show 256*2 = 512 from rfl,tiny_512 a.i.length_pos,←mul_assoc,
    ←div_eq_mul_inv] at hb
  exact hb.trans (div_le_div_of_nonneg_left (zeroPairBudget_nn rates) hn hl)
end Critical.Shield.Method

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSuffixPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room


open Cubic.Feed (Low meanSize)
variable {rates : Contact.Rates} {tail : TailRange}



open TwoLoop.Physical
def PairModes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N U : ℝ) :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) {j : ℕ}, j < g.grid.k →
    ∀ {t : ℝ}, t ∈ g.grid.arc j → ∀ k,
      ‖Cubic.Feed.plain law₀ (h.records s₀ X j t) 0 k‖ ≤
        Real.exp (Projection.rate k * radiusTime t) * (U/N)

theorem PairModes.zero (hp : PairModes W φ m B J R N K)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample x) P R u)
    (hx : Trajectory.Body.Safe β J M x)
    (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) (hj : j < g.grid.k)
    (ht : y ∈ g.grid.arc j) :
    ‖Cubic.Feed.plain law₀ (h.records s₀ X j y) 0 0‖ ≤ K/N := by
  simpa only [Character.basis_zero,one_mul] using hp p hi hx h s₀ X hj ht 0

theorem pair_modes (hc : PeelControl W φ q m 2 B J rates tail)
    (d : Family m) (hr : 5*R ≤ rates.height φ β J) :
    ∀ᶠ N in atTop, PairModes W φ m B J R N (zeroPairBudget rates) := by
  filter_upwards [hc.pair_basis d] with N he M θ g x u p hi hx h s₀ X j hlt t ht k
  obtain ⟨h₀,h₁⟩ := g.mesh_indices x
  have hj' : j < (g.sample x).r.k := hlt.trans_eq h₀
  have ht' : t ∈ (g.sample x).r.arc j := by
    change t ∈ (g.mesh x).arc j
    unfold Mesh.arc Mesh.logPoint
    rwa [← h₀,← h₁]
  have ho : ObservedRecord W φ q m 2 B J rates (g.sample x) ((g.sample x).r.k-1) := by
    refine ⟨g.valid hx,fun l hl => hi.trusted l (hl.trans_le (Nat.sub_le _ _)),?_⟩
    intro l hl z hz
    exact (hi.bound l ((Nat.le_of_lt_succ hl).trans (Nat.sub_le _ _)) z hz).trans_le
      (mul_le_mul_of_nonneg_right hr (g.sample x).i.variance_pos.le)
  rw [h.ordinary_pair s₀ X hlt.le ht]
  exact he (a:=g.sample x) (by rw [g.at_length];exact p.low) ho j hj' t ht' k

open Alarm.OffBall Alarm.OffBall.Collar Alarm.OffBall.Source Alarm.OffBall.Source.Scan
open Outer.Modulation Outer Outer.Residual Tangent.Even

theorem all_pairs
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hb : 0 < B) (b : Family m) (hT : TalentiSharpSobolev4) (R : ℝ) :
    ∀ᶠ J in atTop, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, PairModes W φ m B J R N K := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 b.profiles b.moving hb
  filter_upwards [large_height φ (rateAt D) q.beta (5*R/4)] with J hJ
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt D)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e b.profiles b.moving
    (by norm_num) hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (MeanPath.first W φ m 2 J _ b.profiles b.moving hb hu)
    hp (h J _ e (le_max_right _ _) hu)
  have hr : 5*R ≤ (rateAt D).height φ β J := by linarith only [hJ]
  exact ⟨_,zeroPairBudget_nn _,pair_modes ht b hr⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
