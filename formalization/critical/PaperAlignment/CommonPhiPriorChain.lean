import PaperAlignment.CommonPhiPriorReplay

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

variable {U : ℕ → ℕ → Finset ℕ}

/-- Chain rule with a fixed base event. Conditional probabilities are
written in multiplied form, so zero probability needs no convention. -/
theorem bank_chain {U : Finset ℕ} (p : Finset ℕ → ℝ) (γ : ℕ → ℝ)
    (hp : p ∅ ≤ 1) (hs : ∀ i ∈ U, p (U.filter (i ≤ ·)) ≤
      Real.exp (-(γ i)*n) * p (U.filter (i < ·))) :
    p U ≤ Real.exp (-(∑ i ∈ U, γ i)*n) := by
  induction U using Finset.induction_on_min with
  | h0 => simpa using hp
  | step i T hT ih =>
    have h₀ : i ∉ T := fun h => (lt_irrefl i) (hT i h)
    have h₁ := hs i (Finset.mem_insert_self _ _)
    have hb : (insert i T).filter (i ≤ ·) = insert i T := by
      exact Finset.filter_true_of_mem fun k hk => by
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact le_rfl
        exact (hT k hk).le
    have hc : (insert i T).filter (i < ·) = T := by
      rw [Finset.filter_insert,if_neg (lt_irrefl i)]
      exact Finset.filter_true_of_mem hT
    rw [hb,hc] at h₁
    have hx : ∀ j ∈ T, p (T.filter (j ≤ ·)) ≤ Real.exp (-(γ j)*n) * p (T.filter (j < ·)) := by
      intro j hj
      have hh := hs j (Finset.mem_insert_of_mem hj)
      rwa [Finset.filter_insert,if_neg (not_le_of_gt (hT j hj)),Finset.filter_insert,
        if_neg (not_lt_of_ge (hT j hj).le)] at hh
    refine h₁.trans ((mul_le_mul_of_nonneg_left (ih hx) (Real.exp_pos _).le).trans_eq ?_)
    rw [←Real.exp_add,Finset.sum_insert h₀]
    congr 1
    ring

/-- After fixing a probe and a nominal index, each new (more recent)
column need only have a conditional rate. The cost is summed over the
selected older layers. No independence of these observations is required. -/
def PhysicalChain (k : ℕ) (D J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) (U : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    ∀ r ≤ M, ∀ d ≤ M, (∀ u ∈ U r d, u+1 ≤ j) →
      let S := restore W ⁻¹' h.safe (j-(d+1))
      let prob := fun T => (P₀).real (S ∩ restore W ⁻¹' h.bankEvent ha J l hj i r (E r d) T)
      (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      ∃ γ : ℕ → ℝ, D+14 ≤ ∑ u ∈ U r d, γ u ∧
        ∀ u ∈ U r d, prob ((U r d).filter (u ≤ ·)) ≤
          Real.exp (-(γ u)*n) * prob ((U r d).filter (u < ·))

theorem chain_joint (hp : h.PhysicalChain k D J M ha l E U) :
    h.PhysicalJoint k D J M ha l E U := by
  intro j hj hj' i r hr d hd hju S hs
  obtain ⟨γ,hγ,hh⟩ := hp j hj hj' i r hr d hd hju hs
  let prob := fun T => (P₀).real (S ∩ restore W ⁻¹' h.bankEvent ha J l hj' i r (E r d) T)
  refine (bank_chain prob γ ?_ hh).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hγ) a.pos.le))
  exact measureReal_le_one

end PhiPlane
end Critical.Shield.Prescribed
