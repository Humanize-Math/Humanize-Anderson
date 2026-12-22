import Critical.SpatialLevels

/-!
Section 13, deterministic part of (blocktail). Use the existing insertion
estimate with the auxiliary size N². This leaves the actual heat times,
the operator sequence and M = N^(1/50) unchanged. The center ball in
that estimate now contains the entire ball of radius N⁵ w.
-/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

local notation "ν" => (volume : Measure UnitTorus)
variable {β : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath ShortTest ShortTest.ShortAt
variable {κ K : ℝ} {z : Space Ω} {k : ℕ} {Y : ℕ → Contact (Space Ω) β}

/-- No operator increments on this larger set of source vectors. -/
def WideClear (a : Course (Space Ω) m) (z : Space Ω) : Prop :=
  ∀ i, i < a.r.k → ∀ u : UnitTorusL2,
    (∀ᵐ y ∂ν, y ∉ Metric.closedBall (0:UnitTorus) (24*(a.N^2)^4*Real.sqrt (a.r.t (i+1))) →
      u y = 0) → deltaV a i z u = 0

def WideBudget (q : Plan β) (κ N : ℝ) : Prop :=
  20 ≤ N^2 ∧
  insCost q * Real.exp (-(κ*(N^2)^3))*Real.exp (2*N^2) ≤ (N^2)^(-2:ℝ)

theorem eventually_wide_budget (hk : 0 < κ) (q : Plan β) :
    ∀ᶠ N in atTop, WideBudget q κ N :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually (discard hk q)

theorem Chain.wide_changes (h : Chain a z k w κ K Y) (ha : a.Origin W₀ φ L B)
    (hc : WideClear a z) (huge : WideBudget q κ a.N) (hi : k+i < a.r.k)
    {E F : Set UnitTorus} {hE : MeasurableSet E} {hF : MeasurableSet F}
    (he : E ⊆ Metric.closedBall (0:UnitTorus) (a.N^5*w)) :
    ‖cellProject E hE * ShortLift.R w ((Y (i+1)).G z) *
      insertion a (k+i) w z * ShortLift.R w ((Y i).G z) * cellProject F hF‖ ≤
      a.N^(-2:ℝ) := by
  have hn := zero_lt_one.trans_le h.ladder.large
  have hj : k+(i+1) ≤ a.r.k := hi
  have ht := h.ladder.next_sq i
  have hp := h.ladder.pos (i+1)
  have heq : Real.sqrt (a.r.t (k+i+1)) = radius a.r k w (i+1) := by
    rw [← ht,Real.sqrt_sq hp.le]
  have hm := deltaV_norm ha z hi
  rw [← ht] at hm
  have hz := hc (k+i) hi
  rw [heq] at hz
  have hu : ‖(Y i).G z‖ ≤ radius a.r k w i ^ 2 / β :=
    (show ‖(Y i).G z‖ ≤ (Y i).S/β from ((Y i).solve z).choose_spec.2).trans_eq
      (by rw [(h.start i hi.le).time])
  have hn₂ : a.N ≤ a.N^2 := by nlinarith only [h.ladder.large]
  have hw := (Real.exp_le_exp.mpr (neg_le_neg hn₂)).trans h.terminal
  refine le_trans (wide_step q h.slope huge.1 (h.small i hi.le) (h.small _ hj) hw
    huge.2 (deltaV_adj a (k+i) z) hm hz hu (h.green _ hj 0) ?_)
    (Real.rpow_le_rpow_of_nonpos hn hn₂ (by norm_num))
  have hp₅ : a.N^5 ≤ 24*(a.N^2)^3 := by
    have hh := pow_le_pow_right₀ h.ladder.large (by decide : 5 ≤ 6)
    rw [← pow_mul]
    exact hh.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact he.trans (Metric.closedBall_subset_closedBall
    (mul_le_mul hp₅ (h.ladder.test hj) h.ladder.positive.le (by positivity)))

theorem Chain.wide_levels (h : Chain a z k w κ K Y) (ha : a.Origin W₀ φ L B)
    (hc : WideClear a z) (huge : WideBudget q κ a.N) {n : ℕ} (E : Fin n → Set UnitTorus) (hE : ∀ i, MeasurableSet (E i))
    (hbox : ∀ i, E i ⊆ Metric.closedBall (0:UnitTorus) (a.N^5*w))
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
    exact (h.wide_changes ha hc huge (i := i) (hF := hE l) (hE := hE j) (by omega)
      (hbox j)).trans (le_mul_of_one_le_left (by positivity) (by linarith only [h₀]))

/-- Both cells can be chosen after the sample has been fixed. -/
def PaperCells (N w C : ℝ) (R S : UnitTorusOperator) : Prop :=
  ∀ (E F : Set UnitTorus) (hE : MeasurableSet E) (hF : MeasurableSet F),
    E ⊆ Metric.closedBall (0:UnitTorus) (N^5*w) →
    F ⊆ Metric.closedBall (0:UnitTorus) (N^5*w) →
    (∃ x, E ⊆ Metric.closedBall x w) → (∃ y, F ⊆ Metric.closedBall y w) →
    ‖cellProject E hE * (R-S) * cellProject F hF‖ ≤ C*w^2*N^(-1/50:ℝ)

/-- Undo the w⁻² normalization of `ShortLift.R`. -/
theorem Chain.paper_cells (h : Chain a z k w κ K Y) (ha : a.Origin W₀ φ L B)
    (hc : WideClear a z) (huge : WideBudget q κ a.N) :
    PaperCells a.N w (blockFee q K) ((Y (a.r.k-k)).G z) ((Y 0).G z) := by
  intro E F hE hF e f u v
  let fields (j : Fin 2) := if j = 0 then E else F
  have hm (j : Fin 2) : MeasurableSet (fields j) := by
    unfold fields
    split <;> assumption
  obtain ⟨levels⟩ := h.wide_levels ha hc huge fields hm
    (by intro j; unfold fields; split <;> assumption)
    (by intro j; unfold fields; split <;> assumption)
  have he := levels.bound 0 1
  change ‖cellProject E hE * (ShortLift.R w ((Y (a.r.k-k)).G z) -
    ShortLift.R w ((Y 0).G z)) * cellProject F hF‖ ≤ _ at he
  rw [ShortLift.R, ShortLift.R, ← smul_sub, mul_smul_comm, smul_mul_assoc, norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)] at he
  have hh := (inv_mul_le_iff₀ (sq_pos_of_pos h.ladder.positive)).mp he
  exact hh.trans_eq (by ring)

end Critical.Shield.Spatial
