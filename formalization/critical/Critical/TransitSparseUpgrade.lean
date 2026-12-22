import Critical.TransitSparseStrip
import Critical.TransitSparseJunction

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseUpgradeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

theorem inactive {l : ℕ} (i : Fin (s.grid.tiles l).n) {z : ℕ → Ω}
    (hz : z ∉ h.alarmCell l i) (x : UnitTorus) (hx : x ∈ region s l i) :
    h.mask l z x = 0 := by
  by_contra ht
  apply hz
  have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 l i
  have hr : restore W z ∈ m.active W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l i := by
    rw [active,Paint.active_iff]
    refine ⟨x,hx,?_⟩
    rw [Rule.equation]
    exact ht
  exact he.subset hr

def fixedFee (l : ℕ) (i : Fin (s.grid.tiles l).n) (z : ℕ → Ω) :=
  fee (a₀) (b₀) z (region s l) (measurable_region s l) (blur s l) (h.mask l z)
    q.setup.M (s.grid.t (l+1)) (sandwich (b₀) z v.2.1 (V (i₀) z)) i

theorem fixedFee_nn (l : ℕ) (i : Fin (s.grid.tiles l).n) (z : ℕ → Ω) :
    0 ≤ fixedFee p r h v V l i z :=
  fee_nn (a₀) (b₀) z _ _ _ _ q.setup.nonneg (s.grid.pos _) _ _

theorem fixedFee_bound (l : ℕ) (z : ℕ → Ω) :
    sizeKernel (a₀) (cross (a₀) (b₀) z (sandwich (b₀) z v.2.1 (V (i₀) z)) (s.update l (h.mask l z))) ≤
      ∑ i, (h.alarmCell l i).indicator (fixedFee p r h v V l i) z := by
  have hc : ∀ x, ∃! i, x ∈ region s l i := fun x =>
    ⟨(s.grid.tiles l).label x,rfl,fun _ hi => Eq.symm hi⟩
  refine (fee_size (a₀) (b₀) z _ (measurable_region s l) (blur s l) (h.mask l z)
    q.setup.nonneg (s.grid.pos _) hc (sandwich (b₀) z v.2.1 (V (i₀) z))).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : z ∈ h.alarmCell l i
  · rw [indicator_of_mem hz]
    rfl
  have he := vanish _ (measurable_region s l) _ i (inactive h i hz)
  simp only [indicator_of_not_mem hz,fee,turn,he,norm_zero,mul_zero,zero_mul,add_zero]

theorem fixed_split (hi : i₀ ≤ j₀) (z : ℕ → Ω) :
    sandwich (a₀) z v.2.1 (V (i₀) z) =
      pure (a₀) (b₀) z (sandwich (b₀) z v.2.1 (V (i₀) z)) + ∑ l ∈ Finset.Ico (i₀) (j₀),
        cross (a₀) (b₀) z (sandwich (b₀) z v.2.1 (V (i₀) z)) (s.update l (h.mask l z)) := by
  have he : (a₀).b.ref.D = (b₀).b.ref.D :=
    (h.kinetic_stage _).trans (h.kinetic_stage _).symm
  have hs : (a₀).b.V z - (b₀).b.V z = ∑ l ∈ Finset.Ico (i₀) (j₀),
      s.update l (h.mask l z) := by
    change (h.stage (j₀)).V (restore W z) - (h.stage (i₀)).V (restore W z) = _
    rw [← h.potential,← h.potential,← Finset.sum_Ico_sub (fun k => s.potentialAt k w z) hi]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.evolve,add_sub_cancel_left]
  refine unwind (a₀) (b₀) z he _ hs ?_ v.2.1 (V (i₀) z)
  intro l _ f g
  have hm : Screen.Mask (Screen.multiplication (h.mask l z)) :=
    Screen.multiplication_mask _ (m.range W s.grid h.symbol ⌊A⌋₊ l (h.stage l) (restore W z))
  exact hm.correction_symmetric q.setup.M (s.grid.t (l+1)) (blur s l) f g

def joint (l : ℕ) (i : Fin (s.grid.tiles l).n) (z : ℕ → Ω) :=
  fixedFee p r h v V l i z + amount p h v V l i z

theorem joint_nn (l : ℕ) (i : Fin (s.grid.tiles l).n) (z : ℕ → Ω) :
    0 ≤ joint p r h v V l i z :=
  add_nonneg (fixedFee_nn p r h v V l i z) (amount_nn p h v V l i z)

theorem joint_bound (hi : i₀ ≤ j₀) (z : ℕ → Ω)
    (hc : h.Follows z v (fun k => V k z) (i₀) (j₀)) :
    sizeKernel (a₀) (sandwich (a₀) z v.2.1 (V (j₀) z)) ≤
      sizeKernel (a₀) (pure (a₀) (b₀) z (sandwich (b₀) z v.2.1 (V (i₀) z))) +
      ∑ l ∈ Finset.Ico (i₀) (j₀), ∑ j, (h.alarmCell l j).indicator (joint p r h v V l j) z := by
  refine (dominates p h v V hi z hc).trans ?_
  rw [fixed_split p r h v V hi z]
  refine (add_le_add (sizeKernel_add _ _ _) le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add ((sizeKernel_sum _ _).trans
    (Finset.sum_le_sum (fun l _ => fixedFee_bound p r h v V l z))) le_rfl).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : z ∈ h.alarmCell l i <;> simp [hz,joint]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
