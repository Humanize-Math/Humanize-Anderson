import PaperAlignment.CommonPhiRadiusJoint

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRadiusSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [Nonempty Ω]
def CostlyDelay (k : ℕ) (D J : ℝ) (ha : 0 < α)
    (l : Direct.List) (r d : ℕ) (U : Finset ℕ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    h.costly j i D → (∀ u ∈ U, u+1 ≤ j) →
      let S := restore W ⁻¹' h.safe (j-(d+1))
      (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (P₀).real (S ∩ {z | ∀ u ∈ U, priceAtDelay r d < h.columnReading ha J l hj i r u z}) ≤
        Real.exp (-(D+14)*n)

variable [StandardBorelSpace Ω]
theorem costly_joint (hU : ∀ r d u, u ∈ U r d → d ≤ u)
    (hD : ∀ r ≤ M, ∀ d ≤ M, h.CostlyDelay k D J ha l r d (U r d)) :
    h.CostlyJoint k D J M ha l priceAtDelay U := by
  intro j hj hj' i hcost r hr d hd hju S hs
  have hh := h.phiRestoredRisk ((Nat.sub_le j (d+1)).trans hj'.le)
  refine (h.restored_bank hj' ha J l i r d (priceAtDelay r d) (U r d) (hU r d)).symm.trans_le ?_
  have he : restore W ⁻¹' h.bankEvent ha J l hj' i r (priceAtDelay r d) (U r d) =
      {z | ∀ u ∈ U r d, priceAtDelay r d < h.columnReading ha J l hj' i r u z} := by
    ext z
    simp only [Set.mem_preimage,bankEvent,Set.mem_setOf, h.column_as_excess hj']
  rw [he]
  exact hD r hr d hd j hj hj' i hcost hju (hh.trans_le hs)

end PhiPlane
namespace Delayed
variable {A x₀ Cₘ J α : ℝ} {M : ℕ}

variable [Nonempty Ω] {ha : 0 < α} {l d₀ : Direct.List} {hB : 0 ≤ m.width.B}
def CostlySingle (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ) (ha : 0 < α)
    (l : Direct.List) (r d : ℕ) (U : Finset ℕ) (B : ℝ) (n : ℕ) : Prop :=
  ∀ (a : Gauge W φ m B n) (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
    Site a A x₀ Cₘ i c Gₐ M' →
    ∀ p : AnchorSite a i (center i c M') Gₐ,
      (p.interior.phiPlane p.lower p.upper p.matrix).CostlyDelay (terminalFace a)
        (expense m (sourceExponent m)) J ha l r d U

/-- Only one fixed probe and one fixed tolerance are requested at a time.
The set of delays may be a singleton, or an arbitrarily separated finite
set for a joint deviation estimate. The matrix and cap vary after n. -/
def CostlyObservations (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ) (ha : 0 < α)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r d : ℕ, ∃ U : Finset ℕ, U.Nonempty ∧ (∀ u ∈ U, d ≤ u) ∧
    ∀ᶠ b in atTop, ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      CostlySingle W φ (Selection.method hB d₀ b m) A x₀ Cₘ J ha l r d U B n

variable [StandardBorelSpace Ω]
open PhiPlane (BankCover priceAtDelay energyLimit)

theorem costly_select (hJ : 1 ≤ J) (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (h : CostlyObservations W φ m A x₀ Cₘ J ha l hB d₀) :
    ∃ (M : ℕ) (U : ℕ → ℕ → Finset ℕ), (∀ i j u, u ∈ U i j → j ≤ u) ∧
      (∀ i j, (U i j).Nonempty) ∧
      ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
        BankCover q m' J M ha l priceAtDelay U ∧
        ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
          (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
          Site a A x₀ Cₘ i c Gₐ M' →
          ∀ p : AnchorSite a i (center i c M') Gₐ,
            (p.interior.phiPlane p.lower p.upper p.matrix).CostlyJoint (terminalFace a)
              (expense m' (sourceExponent m')) J M ha l priceAtDelay U := by
  unfold CostlyObservations at h
  choose U hne hU hA using h
  have hs : ∀ i, Tendsto (priceAtDelay i) atTop (𝓝 0) :=
    fun _ => tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M,hM⟩ := Selection.Shadow.Frame.bank_fixed (energyLimit q) hB d₀
    (mul_pos (by norm_num) q.setup.pos) q.setup.ratio hJ m.pos.le hδ ha l priceAtDelay U hU hs
  refine ⟨M,U,hU,hne,?_⟩
  filter_upwards [eventually_ge_atTop M,finite_stage hA M] with b hb hh
  refine ⟨hM b hb,?_⟩
  filter_upwards [hh] with B hB'
  filter_upwards [hB'] with n hn
  intro a i c Gₐ M' hsite p
  apply PhiPlane.costly_joint _ hU
  exact fun r hr d hd => hn r hr d hd a i c Gₐ M' hsite p

end Delayed
end Critical.Shield.Prescribed
