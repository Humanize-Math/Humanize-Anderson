import Critical.SpatialChain

/-! The operator, inverse and test multipliers along this chain are
the actual ones at the listed faces. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {k : ℕ} {Y : ℕ → Contact (Space Ω) β}

def scaleFee (q : Plan β) (K : ℝ) :=
  max (max 4 (2*K)) (max (Spatial.growth q) q.setup.loss.K)

def blockFee (q : Plan β) (K : ℝ) :=
  (scaleFee q K)^4*(1-(Spatial.growth q)⁻¹)⁻¹ + (scaleFee q K)^2

theorem blockFee_nn (q : Plan β) (K : ℝ) : 0 ≤ blockFee q K := by
  have hh := sub_pos.mpr (inv_lt_one_of_one_lt₀ (growth_large q))
  unfold blockFee
  positivity

theorem Chain.levels (h : Chain a z k w κ K Y) (ha : a.Origin W₀ φ L B)
    (hc : Clear a z k) {n : ℕ} (E : Fin n → Set UnitTorus) (hE : ∀ i, MeasurableSet (E i))
    (hbox : ∀ i, E i ⊆ box a.N w)
    (hcell : ∀ i, ∃ x, E i ⊆ Metric.closedBall x w) :
    Nonempty (BlockLevels (fun i => cellProject (E i) (hE i))
      (ShortLift.R w ((Y (a.r.k-k)).G z)) (ShortLift.R w ((Y 0).G z)) a.N (blockFee q K)) := by
  classical
  let r := radius a.r k w
  let f (i) := heat a.a (r i ^ 2/4)
  have hy : ∀ i < a.r.k-k, ∃ D : UnitTorusOperator, ‖D‖ ≤ 4*(r i/w)^(-2:ℝ) ∧
      ∀ u : UnitTorusDomain, scaled w ((Y (i+1)).T z) u = scaled w ((Y i).T z) u -
        (f i * D * f i) (u:UnitTorusL2) + insertion a (k+i) w z u := by
    intro i hi
    have hh : k+i < a.r.k := by omega
    exact migrate (h.start i hh.le) (h.start (i+1) hh) (h.ladder.pos i)
      (h.ladder.ratio hh).1 h.ladder.positive z
  choose! D hD hd using hy
  let C := scaleFee q K
  have h₀ : 4 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : 2*K ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : Spatial.growth q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : q.setup.loss.K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hg := zero_lt_one.trans (growth_large q)
  have hn := zero_lt_one.trans_le h.ladder.large
  have hw := h.ladder.positive
  have hm : 0 ≤ C := by linarith only [h₀]
  have hc' : C ≤ C*a.N^(1/2000:ℝ) := le_mul_of_one_le_right hm
    (Real.one_le_rpow h.ladder.large (by norm_num))
  refine ⟨{
    m := a.r.k-k
    A := fun i => scaled w ((Y i).T z)
    B := fun i => ShortLift.R w ((Y i).G z)
    F := f
    C := D
    V := fun i => insertion a (k+i) w z
    r := fun i => r i/w
    L := C
    q := (Spatial.growth q)⁻¹
    nonneg := hm
    ratio := by positivity
    small := inv_lt_one_of_one_lt₀ (growth_large q)
    large := h.ladder.large
    count := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      (a.r.count.trans (mul_le_mul_of_nonneg_right h₃ hn.le))
    start := rfl
    finish := rfl
    inverse := fun i _ => scaled_inv hw ((Y i).inverse z)
    step := hd
    lower := fun i hi => h.ladder.stretch (by omega)
    geometric := fun i hi => (h.ladder.geo (i := i) (by omega)).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
    middle := ?_
    left := ?_
    right := ?_
    insertion := ?_
    budget := le_rfl }⟩
  · intro i hi
    have hp : 0 < r i := h.ladder.pos _
    exact (hD i hi).trans (mul_le_mul_of_nonneg_right h₀ (by positivity))
  · intro i hi j
    have hh : k+i < a.r.k := by omega
    have hp : 0 < r i := h.ladder.pos _
    obtain ⟨x,hx⟩ := hcell j
    exact (scaled_left (h.tests _ hh) h.nn hw h.bottom (h.ladder.test hh.le)
      (h.ladder.ratio hh).1 (h.ladder.ratio hh).2 hx).trans
      (mul_le_mul_of_nonneg_right (h₁.trans hc') (by positivity))
  · intro i hi j
    have hh : k+i < a.r.k := by omega
    have hp : 0 < r i := h.ladder.pos _
    obtain ⟨x,hx⟩ := hcell j
    exact (scaled_right (h.tests _ hh.le) (frozen_adj _ _) hw h.bottom
      (h.ladder.test hh.le) hx).trans (mul_le_mul_of_nonneg_right
        ((by linarith only [h₁,h.nn] : K ≤ C).trans hc') (by positivity))
  · intro i hi j l
    exact (h.changes ha hc (i := i) (hF := hE l) (hE := hE j) (by omega)
      (hbox j)).trans (le_mul_of_one_le_left (by positivity) (by linarith only [h₀]))

end Critical.Shield.Spatial
