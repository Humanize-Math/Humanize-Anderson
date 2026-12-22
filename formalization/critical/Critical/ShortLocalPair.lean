import Critical.ShortLiftArc

/-! Composition and duality for both signs of the same exponential
weight. No normality of a composed operator is required. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}

def Forward (l : C(UnitTorus,ℝ)) (T : UnitTorusOperator) (K : ℝ) :=
  ∀ u : UnitTorusL2, ‖Decay.weight l (T u)‖ ≤ K*‖Decay.weight l u‖

structure Pair (l : C(UnitTorus,ℝ)) (T : UnitTorusOperator) (K : ℝ) : Prop where
  nn : 0 ≤ K
  direct : Forward l T K
  back : Forward l T.adjoint K

theorem Forward.mono (h : Forward l T K) (hk : K ≤ B) : Forward l T B :=
  fun u => (h u).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

theorem Forward.mul (h : Forward l T K) (g : Forward l S B) (hk : 0 ≤ K) :
    Forward l (T*S) (K*B) := fun u =>
  (h (S u)).trans ((mul_le_mul_of_nonneg_left (g u) hk).trans_eq (mul_assoc _ _ _).symm)

theorem Forward.add (h : Forward l T K) (g : Forward l S B) :
    Forward l (T+S) (K+B) := by
  intro u
  rw [ContinuousLinearMap.add_apply,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h u) (g u))

theorem Forward.sub (h : Forward l T K) (g : Forward l S B) :
    Forward l (T-S) (K+B) := by
  intro u
  rw [ContinuousLinearMap.sub_apply,map_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h u) (g u))

theorem Forward.smul (h : Forward l T K) (a : ℂ) : Forward l (a • T) (‖a‖*K) := by
  intro u
  rw [ContinuousLinearMap.smul_apply,map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem Pair.mono (h : Pair l T K) (hk : K ≤ B) : Pair l T B :=
  ⟨h.nn.trans hk,h.direct.mono hk,h.back.mono hk⟩

theorem Pair.adjoint (h : Pair l T K) : Pair l T.adjoint K :=
  ⟨h.nn,h.back,by rw [ContinuousLinearMap.adjoint_adjoint]; exact h.direct⟩

theorem Pair.mul (h : Pair l T K) (g : Pair l S B) : Pair l (T*S) (K*B) := by
  refine ⟨mul_nonneg h.nn g.nn,h.direct.mul g.direct h.nn,?_⟩
  rw [show (T*S).adjoint = S.adjoint*T.adjoint from ContinuousLinearMap.adjoint_comp T S,
    mul_comm K]
  exact g.back.mul h.back g.nn

theorem Pair.add (h : Pair l T K) (g : Pair l S B) : Pair l (T+S) (K+B) :=
  ⟨add_nonneg h.nn g.nn,h.direct.add g.direct,by rw [map_add]; exact h.back.add g.back⟩

theorem Pair.sub (h : Pair l T K) (g : Pair l S B) : Pair l (T-S) (K+B) :=
  ⟨add_nonneg h.nn g.nn,h.direct.sub g.direct,by rw [map_sub]; exact h.back.sub g.back⟩

theorem Pair.scale (h : Pair l T K) (hc : 0 ≤ c) : Pair l ((c:ℂ) • T) (c*K) := by
  have he : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real,Real.norm_of_nonneg hc]
  refine ⟨mul_nonneg hc h.nn,?_,?_⟩
  · simpa only [he] using h.direct.smul (c:ℂ)
  rw [map_smulₛₗ,Complex.conj_ofReal]
  simpa only [he] using h.back.smul (c:ℂ)

theorem pair_symm (hk : 0 ≤ K) (h : Forward l T K)
    (hs : ∀ u v, ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ) : Pair l T K := by
  have he : T.adjoint = T := by
    ext x : 1
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,hs]
  exact ⟨hk,h,he.symm ▸ h⟩

theorem pair_one (l : C(UnitTorus,ℝ)) : Pair l 1 1 :=
  pair_symm zero_le_one (fun _ => by rw [one_mul]; exact le_rfl) (fun _ _ => rfl)

theorem Pair.growing (h : Pair l T K) : Forward (-l) T K := by
  intro u
  let v := Decay.weight (-l) (T u)
  have he : Decay.weight l (Decay.weight (-l) v) = v := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight l)
      (Decay.weight (-l) v),torusMultiplication_coe (unitTorusExponentialWeight (-l)) v]
        with z hz ht
    rw [Decay.weight,hz,Decay.weight,ht,← mul_assoc]
    change (Real.exp (l z):ℂ) * (Real.exp (-(l z)):ℂ) * v z = v z
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  have hg : ‖Decay.weight l (T.adjoint (Decay.weight (-l) v))‖ ≤ K*‖v‖ :=
    (h.back _).trans_eq (congrArg (fun u' => K*‖u'‖) he)
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · exact hz.ge.trans (mul_nonneg h.nn (norm_nonneg _))
  apply le_of_mul_le_mul_right _ hz
  calc
    ‖v‖ * ‖v‖ = (⟪v,v⟫_ℂ).re := by rw [← sq]; exact norm_sq_eq_re_inner (𝕜 := ℂ) v
    _ = (⟪u,T.adjoint (Decay.weight (-l) v)⟫_ℂ).re := by
      exact congrArg Complex.re ((weight_sym (ψ := -l) (T u) v).symm.trans
        (ContinuousLinearMap.adjoint_inner_right T u _).symm)
    _ ≤ _ := (Complex.re_le_norm _).trans ((Contact.inner_weight l u _).trans
      ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans_eq (by ring)))

end Critical.ShortTest.ShortAt.Locality
