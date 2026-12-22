import PaperAlignment.CommonPhiDelayedDirection

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRadiusJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Only observations of probability above the entire tile budget need
an earlier-time estimate. -/
def costly (j : ℕ) (i : Fin (a.grid.tiles j).n) (D : ℝ) : Prop :=
  Real.exp (-(D+13)*n) < (Q₀).real (h.safe j ∩ h.localFailure j i)
def CostlyJoint (k : ℕ) (D J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) (U : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    h.costly j i D → ∀ r ≤ M, ∀ d ≤ M, (∀ u ∈ U r d, u+1 ≤ j) →
      let S := h.safe (j-(d+1))
      (Q₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (Q₀).real (S ∩ h.bankEvent ha J l hj i r (E r d) (U r d)) ≤
        Real.exp (-(D+14)*n)

theorem costly_first (nonempty : ∀ r d, (U r d).Nonempty) (hc : BankCover q m J M ha l E U) (hk : k ≤ a.grid.k)
    (hn : (M:ℝ)/β ≤ n) (hw : m.width.B/m.C+1 ≤ n) (hM : ((M:ℝ)+1)^2 ≤ n)
    (hK : |q.setup.loss.K| ≤ n)
    (hclip : (Q₀).real h.clip ≤ Real.exp (-(D+3)*n))
    (hp : h.CostlyJoint k D J M ha l E U) : h.FirstBound k D := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj i
    by_cases hcost : h.costly j i D
    swap
    · exact le_of_not_gt hcost
    have hj' := hj.trans_le hk
    let bad (r d : Fin (M+1)) :=
      h.safe (j-(d.val+1)) ∩
      {z | (∀ u ∈ U r d, u+1 ≤ j) ∧ z ∈ h.bankEvent ha J l hj' i r (E r d) (U r d)}
    let T := Real.exp (-(D+14)*n)
    have he : h.safe j ∩ h.localFailure j i ⊆ ⋃ r, ⋃ u, bad r u := by
      rintro z ⟨hs,hz⟩
      obtain ⟨r,hr,u,hu,hh⟩ := h.bank_covered hj' z hc hn hw i hz
      exact mem_iUnion₂.mpr ⟨⟨r,Nat.lt_succ.mpr hr⟩,⟨u,Nat.lt_succ.mpr hu⟩,
        h.safe_antitone (Nat.sub_le _ _) hs,(fun k hk => (hh k hk).1),fun k hk => (hh k hk).2⟩
    have hs (r u : Fin (M+1)) : (Q₀).real (bad r u) ≤ T := by
      by_cases hu : ∀ b ∈ U r u, b+1 ≤ j
      · have hJ : j-(u.val+1) < j := by
          obtain ⟨b,hb⟩ := nonempty r u
          have := hu b hb
          omega
        have hh := h.first_price (D:=D) (hJ.trans hj').le hK hclip
          (fun l hl => ih l (hl.trans hJ) ((hl.trans hJ).trans hj))
        apply le_trans _ (hp j hj hj' i hcost r (Nat.le_of_lt_succ r.isLt)
          u (Nat.le_of_lt_succ u.isLt) hu hh)
        exact measureReal_mono fun _ hz => ⟨hz.1,hz.2.2⟩
      · rw [show bad r u = ∅ by ext; simp [bad,hu],measureReal_empty]
        unfold T
        positivity
    have hu (r : Fin (M+1)) : (Q₀).real (⋃ u, bad r u) ≤ (M+1:ℝ)*T := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
        (s := Finset.univ) (fun u _ => hs r u)).trans_eq ?_)
      simp
    have ht : (Q₀).real (⋃ r, ⋃ u, bad r u) ≤ ((M:ℝ)+1)^2*T := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
        (s := Finset.univ) (fun r _ => hu r)).trans_eq ?_)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    refine (measureReal_mono he).trans (ht.trans ?_)
    refine (mul_le_mul_of_nonneg_right (hM.trans (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp n))) (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    congr 1
    ring

end PhiPlane
end Critical.Shield.Prescribed
