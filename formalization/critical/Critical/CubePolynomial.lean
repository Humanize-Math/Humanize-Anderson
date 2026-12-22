import Critical.CubeMonomial
import Critical.CubeTaylor
import Critical.CubeApprox

/-! The polynomial test space works across all frequencies with a
prescribed upper bound on the phase inside the observation region. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

def coeff (z : UnitTorus) (k : Grid 4) {m : ℕ} (p : Powers m) : ℂ :=
  torusOperatorModeFn 1 k z * ∏ i, (angular k i)^(p i).val / ((p i).val.factorial:ℂ)

theorem identity (z : UnitTorus) (k : Grid 4) (m : ℕ) (x : UnitTorus) :
    (∑ p : Powers m, coeff z k p * monomial z p x) =
      torusOperatorModeFn 1 k z * ∏ i, poly m (phase z k x i) := by
  let f (i : Fin 4) (j : Fin m) := (phase z k x i)^j.val / (j.val.factorial:ℂ)
  have he := Finset.prod_univ_sum (fun _ : Fin 4 => (Finset.univ : Finset (Fin m))) f
  rw [Fintype.piFinset_univ] at he
  change _ = _ * (∏ i, ∑ j, f i j)
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff,monomial,mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [div_mul_eq_mul_div,← mul_pow]
  rfl

structure Restricts (T : UnitTorusOperator) (z : UnitTorus) (R : ℝ) : Prop where
  norm : ‖T‖ ≤ 1
  acts : ∀ u, ∀ᵐ x ∂(volume : Measure UnitTorus),
    ‖T u x‖ ≤ ‖u x‖ ∧ (R < dist x z → T u x = 0)

variable {T : UnitTorusOperator} {z : UnitTorus} {R u : ℝ} {m : ℕ}

theorem Restricts.local_norm (h : Restricts T z R) {v : UnitTorusL2} {C : ℝ} (hc : 0 ≤ C)
    (hv : ∀ᵐ x ∂(volume : Measure UnitTorus), dist x z ≤ R → ‖v x‖ ≤ C) :
    ‖T v‖ ≤ C := by
  have hb : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖T v x‖ ≤ C := by
    filter_upwards [h.acts v,hv] with x hx hv'
    rcases le_or_gt (dist x z) R with he|he
    · exact hx.1.trans (hv' he)
    · rw [hx.2 he,norm_zero]
      exact hc
  exact unitTorusLp_norm_le_of_bound hc hb

theorem Restricts.low (h : Restricts T z R) (k : Grid 4)
    (hp : ∀ x, dist x z ≤ R → ∀ i, ‖phase z k x i‖ ≤ u)
    (he : Real.exp (2*u) / 2^m ≤ 1) :
    ∃ v ∈ space z T m, ‖T (basis k) - v‖ ≤ Real.exp (2*u) / 2^m * 16 := by
  let c : Powers m → ℂ := coeff z k
  refine ⟨_,belongs z T c,?_⟩
  rw [← map_sub,basis,torusOperatorFourierBasis_apply]
  apply h.local_norm (by positivity)
  filter_upwards [Lp.coeFn_sub (torusOperatorMode 1 k) (∑ p, c p • vector z p),
    torusOperatorMode_coe (L := 1) k,combination z c Finset.univ] with x hx hm hs
  intro hd
  rw [hx,Pi.sub_apply,hm,hs,show c = coeff z k from rfl,identity,centered z k x,← mul_sub,
    norm_mul,mode_norm,one_mul]
  exact products (phase_norm z k x) (fun i => scalar m _ (hp x hd i)) he

end Critical.Cube
