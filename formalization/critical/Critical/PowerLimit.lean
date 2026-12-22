import Critical.NodeMeasurable

/-! A direct power-method proof of strong convergence, valid also
at a multiple eigenvalue. The real parts of the moments are decreasing.
This controls the distance between two powers by a telescoping difference
of their squared norms. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

structure Firm (S : Operator) : Prop where
  swap : ∀ u v : UnitTorusL2, ⟪S u,v⟫_ℂ = ⟪u,S v⟫_ℂ
  lower : ∀ u : UnitTorusL2, ‖S u‖^2 ≤ (⟪S u,u⟫_ℂ).re

def iterate (S : Operator) (x : UnitTorusL2) : ℕ → UnitTorusL2
  | 0 => x
  | n+1 => S (iterate S x n)

variable {S : Operator} (h : Firm S) (x : UnitTorusL2)
include h

theorem Firm.contract : ‖S x‖ ≤ ‖x‖ := by
  have he := (h.lower x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm (S x) x))
  rw [sq] at he
  rcases (norm_nonneg (S x)).eq_or_lt with hh | hh
  · rw [← hh]; exact norm_nonneg _
  exact le_of_mul_le_mul_left he hh

theorem Firm.fold (i j : ℕ) :
    ⟪iterate S x (i+j),x⟫_ℂ = ⟪iterate S x i,iterate S x j⟫_ℂ := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i+j.succ = i.succ+j by omega,ih,iterate,h.swap,iterate]

theorem Firm.decreasing :
    Antitone (fun n => (⟪iterate S x n,x⟫_ℂ).re) := by
  apply antitone_nat_of_succ_le
  intro n
  rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [show k+k+1=k.succ+k by omega,h.fold,h.fold,iterate]
    have hb := (Complex.re_le_norm ⟪S (iterate S x k),iterate S x k⟫_ℂ).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (h.contract (iterate S x k)) (norm_nonneg _)))
    rw [← sq,norm_sq_eq_re_inner (𝕜 := ℂ)] at hb
    exact hb
  · rw [show 2*k+1+1=k.succ+k.succ by omega,show 2*k+1=k.succ+k by omega,
      h.fold,h.fold,iterate]
    have he := h.lower (iterate S x k)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)] at he
    exact he

theorem Firm.cauchy : CauchySeq (iterate S x) := by
  let f (n : ℕ) := ‖iterate S x n‖^2
  have hm : Antitone f := antitone_nat_of_succ_le fun n =>
    pow_le_pow_left₀ (norm_nonneg _) (h.contract (iterate S x n)) _
  have hb : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨i,rfl⟩; exact sq_nonneg _⟩
  refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt (f n - ⨅ k, f k)) ?_ ?_
  · intro n m hnm
    apply Real.le_sqrt_of_sq_le
    have hu := h.decreasing x (show n+m ≤ m+m by omega)
    dsimp only at hu
    rw [h.fold,h.fold] at hu
    have hv : f m ≤ (⟪iterate S x n,iterate S x m⟫_ℂ).re := by
      unfold f
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact hu
    rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ)]
    change f n - 2*(⟪iterate S x n,iterate S x m⟫_ℂ).re + f m ≤ _
    linarith only [hv,ciInf_le hb m]
  · simpa only [sub_self,Real.sqrt_zero] using
      ((tendsto_atTop_ciInf hm hb).sub_const (⨅ k, f k)).sqrt

omit h in
def projection (S : Operator) (x : UnitTorusL2) := limUnder atTop (iterate S x)

theorem Firm.limit : Tendsto (iterate S x) atTop (𝓝 (projection S x)) :=
  by
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (h.cauchy x)
    rwa [projection,hz.limUnder_eq]

theorem Firm.fixed : S (projection S x) = projection S x := by
  have ht := h.limit x
  exact tendsto_nhds_unique (S.continuous.continuousAt.tendsto.comp ht)
    (ht.comp (tendsto_add_atTop_nat 1))

theorem Firm.approx {v : UnitTorusL2} (hv : S v = v) :
    ‖projection S x - v‖ ≤ ‖x-v‖ := by
  refine le_of_tendsto ((h.limit x).sub_const v).norm (.of_forall ?_)
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have he := h.contract (iterate S x n - v)
    rw [map_sub,hv] at he
    exact he.trans ih

end Critical.Modes
