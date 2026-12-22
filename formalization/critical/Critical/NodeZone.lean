import Critical.NodeUpdate
import Critical.CollarShift

/-! Dissipation at a scalar imaginary parameter, in both signs. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {T W : UnitTorusOperator} {σ H : ℝ} {p q : UnitTorusL2}

def Absorbs (A : Hamiltonian) (σ : ℝ) :=
  ∀ u : UnitTorusDomain, σ*‖(u:UnitTorusL2)‖^2 ≤ ‖⟪A u,(u:UnitTorusL2)⟫_ℂ‖

theorem Absorbs.dual (ha : Absorbs A σ) (h : Dual A B) : Absorbs B σ := by
  intro u
  refine (ha u).trans_eq ?_
  rw [h u u, norm_inner_symm]

theorem Absorbs.solution (ha : Absorbs A σ) (hr : IsDomainInverse A R)
    (f : UnitTorusL2) : σ*‖R f‖^2 ≤ ‖⟪f,R f⟫_ℂ‖ := by
  have he := ha ⟨_,hr.inDomain f⟩
  rw [hr.apply_inverse] at he
  exact he

theorem scalar {Ω : Type} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
    (P : UnitTorusOperator) (a σ x : ℝ) :
    Absorbs (LocalAverage.pencil b ω P a σ x) σ := by
  intro u
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [LocalAverage.pencil_form,Complex.ofReal_im,zero_mul,zero_mul,add_zero]

theorem charge (d : Zone A P t C) (e : Zone B P t C)
    (ht : 0 < t) (hs : 0 < σ) (hu : t*σ ≤ 1) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h : Dual A B) (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (hd : d.cut = e.cut) (hf : e.Source f L) (hk : d.Source k L)
    (hm : Absorbs A σ) (up : Update R T W σ H)
    (hp : ‖p‖ ≤ ‖W‖*L) (hq : ‖q‖ ≤ ‖W‖*L) :
    t*‖⟪k+q,T (f+p)⟫_ℂ‖ ≤ (1+8*H^2)*(L*L*factor C (factor C (localNorm P R t))) := by
  refine up.estimate (S := S) ht hs hl hp hq (fun x => ?_) ?_ ?_ ?_ ?_
  · rw [← inner_conj_symm,h.inverse ha hb,inner_conj_symm]
  · exact d.single e ht hc hl hl h ha hb hd hf hk
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hm.solution ha f) ht.le).trans
      (d.single e ht hc hl hl h ha hb hd hf (d.transfer e h hd hf))
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((hm.dual h).solution hb k) ht.le).trans ?_
    have he := e.single d ht hc hl hl h.flip hb ha hd.symm hk (e.transfer d h.flip hd.symm hk)
    rwa [h.norm ha hb] at he
  · refine (mul_le_of_le_one_left (sq_nonneg L) hu).trans ?_
    rw [sq]
    exact le_mul_of_one_le_right (mul_self_nonneg L) (by
      unfold factor
      have hh := norm_nonneg (t⁻¹ • (P*R*P.adjoint))
      have h₀ : 0 ≤ localNorm P R t := hh
      have hx : 0 ≤ (C+3)*(2+(C+3)*localNorm P R t) := by positivity
      linarith only [hx])

end Critical.Collar.Node
