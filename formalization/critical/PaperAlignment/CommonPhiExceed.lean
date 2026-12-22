import PaperAlignment.CommonPhiCover

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiExceedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The two physical observations are the squared norm of the
resolvent response and the effective energy of the same heat-smoothed
test. Each exceptional event concerns one deterministic earlier test. -/
def EarlierBudget (k : ℕ) (D J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    ∃ c ∈ Icc (0:ℝ) J, ∀ r ≤ M, ∀ u ≤ M, u+1 ≤ j →
      let f := (l.probe r).asLp
      let x := fun z => h.earlier hj i z u
      let b := E r u + 1/((M:ℝ)+1)
      let T := Real.exp (-(D+14)*n)
      (Q₀).real {z | b < ‖(x z).p.state ((x z).heat ha.le f)‖^2 - c*‖f‖^2} ≤ T ∧
      (Q₀).real {z | b < c*‖f‖^2 - ‖(x z).p.state ((x z).heat ha.le f)‖^2} ≤ T ∧
      (Q₀).real {z | b < (x z).s *
        (⟪(x z).heat ha.le f,(x z).p.effective ((x z).heat ha.le f)⟫_ℂ).re} ≤ T

private theorem combine {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {T b c : ℝ} (f g : Z → ℝ)
    (h₁ : μ.real {z | b < f z - c} ≤ T)
    (h₂ : μ.real {z | b < c - f z} ≤ T)
    (h₃ : μ.real {z | b < g z} ≤ T) :
    μ.real {z | b < max |f z-c| (g z)} ≤ 3*T := by
  let S := {z | b < f z - c}
  let U := {z | b < c - f z}
  let V := {z | b < g z}
  have hs : {z | b < max |f z-c| (g z)} ⊆ (S ∪ U) ∪ V := by
    intro z hz
    change b < max |f z-c| (g z) at hz
    rcases lt_max_iff.mp hz with hz|hz
    · left
      rcases lt_abs.mp hz with hz|hz
      · exact Or.inl hz
      · exact Or.inr (show b < c - f z by linarith only [hz])
    exact Or.inr hz
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)))

theorem exclusion (hc : Covers q m J M ha l E) (hk : k ≤ a.grid.k)
    (hn : (M:ℝ)/β ≤ n) (hw : m.width.B/m.C+1 ≤ n) (hM : 3*((M:ℝ)+1)^2 ≤ n)
    (hp : h.EarlierBudget k D J M ha l E) : h.Exclusion k D := by
  intro j hj i
  have hj' := hj.trans_le hk
  obtain ⟨c,hc',hf⟩ := hp j hj hj' i
  let bad (r u : Fin (M+1)) :=
    {z | u.val+1 ≤ j ∧ E r u + 1/((M:ℝ)+1) <
      Shadow.Frame.price (h.earlier hj' i z u) ha c (l.probe r)}
  let T := Real.exp (-(D+14)*n)
  have he : h.localFailure j i ⊆ ⋃ r, ⋃ u, bad r u := by
    intro z hz
    obtain ⟨r,hr,u,hu,hj'',hh⟩ := h.covered hj' z hc hn hw i hz c hc'
    exact mem_iUnion₂.mpr ⟨⟨r,Nat.lt_succ.mpr hr⟩,⟨u,Nat.lt_succ.mpr hu⟩,hj'',hh⟩
  have hs (r u : Fin (M+1)) : (Q₀).real (bad r u) ≤ 3*T := by
    by_cases hu : u.val+1 ≤ j
    · obtain ⟨h₁,h₂,h₃⟩ := hf r (Nat.le_of_lt_succ r.isLt) u (Nat.le_of_lt_succ u.isLt) hu
      exact (measureReal_mono (fun _ hz => hz.2)).trans (combine _ _ h₁ h₂ h₃)
    · rw [show bad r u = ∅ by ext; simp [bad,hu],measureReal_empty]
      unfold T
      positivity
  have hu (r : Fin (M+1)) : (Q₀).real (⋃ u, bad r u) ≤ (M+1:ℝ)*(3*T) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun u _ => hs r u)).trans_eq ?_)
    simp
  have ht : (Q₀).real (⋃ r, ⋃ u, bad r u) ≤ 3*((M:ℝ)+1)^2*T := by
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
