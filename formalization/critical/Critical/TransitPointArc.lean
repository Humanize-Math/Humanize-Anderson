import Critical.TransitPointCut

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointArcInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


variable {τ ε M E F R : ℝ} {hτ : 0 < τ}
    {T U : UnitTorusOperator}

theorem Warms.mono (h : Warms hτ M E T) (hk : M ≤ R) (hf : E ≤ F) :
    Warms hτ R F T := fun f _ he => (h f he).mono
      (mul_le_mul_of_nonneg_right hk ((norm_nonneg _).trans he))
      (mul_le_mul_of_nonneg_right hf ((norm_nonneg _).trans he))

theorem Warms.add (h : Warms hτ M E T) (k : Warms hτ R F U) :
    Warms hτ (M+R) (E+F) (T+U) := by
  intro f C he
  rw [ContinuousLinearMap.add_apply,add_mul,add_mul]
  exact (h f he).add (k f he)

theorem warms_zero (hτ : 0 < τ) :
    Warms hτ 0 0 0 := by
  intro f F he
  exact ⟨0,by simp,by simp⟩

variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}

def price (s : Gauge W φ m B A) (i j : ℕ) :=
  ∑ l ∈ Finset.Ico i j, priceAt s l

theorem warms_arc (h : s.Room w) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
    (u : ℕ → Ω) (hs : τ ≤ s.grid.t i/(⌊A⌋₊:ℝ)^2) :
    Warms hτ (price s i j) (leak ⌊A⌋₊ * price s i j)
      (s.potentialAt j w u - s.potentialAt i w u) := by
  induction hi with
  | refl => simpa [price] using warms_zero hτ
  | @step j hle ih =>
    have hu := hs.trans (div_le_div_of_nonneg_right
      (s.grid.increasing (Nat.le.step hle) hj) (sq_nonneg _))
    rw [h.evolve,add_sub_right_comm,price,Finset.sum_Ico_succ_top hle,mul_add]
    exact (ih (Nat.le_of_succ_le hj)).add (warm_update h j u hu)

theorem price_nonneg (s : Gauge W φ m B A) (i j : ℕ) :
    0 ≤ price s i j :=
  Finset.sum_nonneg fun l _ => div_nonneg q.setup.nonneg (s.grid.pos (l+1)).le

theorem price_le (s : Gauge W φ m B A) (i j : ℕ) (hj : j ≤ s.grid.k) :
    price s i j ≤ (s.grid.k:ℝ)*(q.setup.M/s.grid.t i) := by
  refine (Finset.sum_le_card_nsmul _ _ (q.setup.M/s.grid.t i) ?_).trans ?_
  · intro l hl
    have hu := Finset.mem_Ico.mp hl
    exact div_le_div_of_nonneg_left q.setup.nonneg (s.grid.pos i) (s.grid.increasing
      (hu.1.trans (Nat.le_succ l)) (hu.2.trans_le hj))
  · rw [nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj))
      (div_nonneg q.setup.nonneg (s.grid.pos _).le)

variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y

theorem legs (hτ : 0 < τ) (hi : i₀ ≤ j₀) (hs : τ ≤ s.grid.t i₀/(⌊A⌋₊:ℝ)^2)
    (ha : τ < (a₀).S/16) (hb : τ ≤ (b₀).S/16) {C : ℝ}
    (hc : ∀ t : UnitTorus, ‖physicalHeatVector (L := 1) (sub_pos.mpr ha) t‖ ≤ C)
    (u : ℕ → Ω) (t : UnitTorus) :
    leg (a₀) (b₀) u hτ (prepSize (a₀) (b₀) (price s i₀ j₀) C)
      (leak ⌊A⌋₊ * price s i₀ j₀ * columnSize (a₀) C) (columnSize (a₀) C) t := by
  have hw := warms_arc (hτ := hτ) h hi p.bound u hs
  rw [h.potential,h.potential] at hw
  exact leg_of_warms (a₀) (b₀) u hτ ha hb hw t (hc t)

end Gauge.Shot
end Critical.Shield.Method.Vary
