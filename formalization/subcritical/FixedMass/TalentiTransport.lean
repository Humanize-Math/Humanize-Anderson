import FixedMass.TalentiMarginal

/-!
Triangular transport on boxes. First rearrange the marginal on the last n
coordinates. Then rearrange the first coordinate, conditioning on those n
coordinates. The marginal factors cancel in the diagonal product.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass


private theorem talentiTransport_zero {R S : ℝ} (f g : Coordinates 0 → ℝ)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    Nonempty (TalentiTransport R S f g) := by
  have he (r : ℝ) (x : Coordinates 0) : talentiCube 0 r = Measure.dirac x := by
    rw [talentiCube_pi]
    exact Measure.pi_of_empty _ x
  refine ⟨⟨id,0,continuous_id,fun i ↦ Fin.elim0 i,?_,?_⟩⟩
  · intro x
    rw [he R x,he S x,integral_dirac,integral_dirac,Fintype.prod_empty,id_eq]
    field_simp [(hf x).ne',(hg x).ne']
  · intro H _
    rw [he R 0,he S 0]
    simp only [integral_dirac,id_eq]
    exact (show ∀ a b c : ℝ, 0 < c → a * b = b / c * (a * c) from by
      intro a b c hc
      field_simp
      ring) _ _ _ (hg _)

variable {n : ℕ} {R S : ℝ} {f g : Coordinates (n+1) → ℝ}

private theorem talentiTransport_push (hS : 0 < S)
    (hf : Continuous f) (hg : Continuous g) (hg' : ∀ x, 0 < g x)
    (p : TalentiTransport R S (talMarg R f) (talMarg S g))
    (q : Coordinates n × ℝ → ℝ) (hq : Continuous q)
    (hline : ∀ x (L : ℝ → ℝ), Continuous L →
      (∫ t, L (q (x,t)) * f (talCons t x) ∂talentiLineMeasure R) =
        talMarg R f x / talMarg S g (p.T x) *
          ∫ t, L t * g (talCons t (p.T x)) ∂talentiLineMeasure S)
    (H : Coordinates (n+1) → ℝ) (hH : Continuous H) :
    (∫ x, H (talCons (q (talTail x,x 0)) (p.T (talTail x))) * f x ∂talentiCube (n+1) R) =
      ((∫ x, f x ∂talentiCube (n+1) R) / (∫ y, g y ∂talentiCube (n+1) S)) *
        ∫ y, H y * g y ∂talentiCube (n+1) S := by
  let L (y : Coordinates n) := talMarg S (fun z ↦ H z * g z) y / talMarg S g y
  have hL : Continuous L := (continuous_talMarg hS (hH.mul hg)).div
    (continuous_talMarg hS hg) (fun y ↦ (talMarg_pos hS hg hg' y).ne')
  have hc : Continuous (fun x : Coordinates (n+1) ↦
      H (talCons (q (talTail x,x 0)) (p.T (talTail x))) * f x) :=
    (hH.comp (continuous_talCons (hq.comp (continuous_talTail.prodMk (continuous_apply 0)))
      (p.cont.comp continuous_talTail))).mul hf
  rw [talentiCube_marginal R hc,talentiCube_marginal R hf,talentiCube_marginal S hg,
    talentiCube_marginal S (hH.mul hg)]
  refine Eq.trans ?_ ((p.transport L hL).trans ?_)
  · apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    dsimp only [talMarg]
    simp only [talTail_cons,talCons_zero]
    rw [hline x (fun t ↦ H (talCons t (p.T x)))
      (hH.comp (continuous_talCons continuous_id continuous_const))]
    change _ = (talMarg S (fun z ↦ H z * g z) (p.T x) / talMarg S g (p.T x)) * talMarg R f x
    unfold talMarg
    ring
  · congr 1
    apply integral_congr_ae
    exact .of_forall fun y ↦ div_mul_cancel₀ _ (talMarg_pos hS hg hg' y).ne'

set_option maxHeartbeats 1500000 in
private theorem talentiTransport_step (hR : 0 < R) (hS : 0 < S)
    (hf : Continuous f) (hg : Continuous g) (hf' : ∀ x, 0 < f x) (hg' : ∀ x, 0 < g x)
    (p : TalentiTransport R S (talMarg R f) (talMarg S g)) :
    Nonempty (TalentiTransport R S f g) := by
  let F (z : Coordinates n × ℝ) := f (talCons z.2 z.1)
  let G (z : Coordinates n × ℝ) := g (talCons z.2 (p.T z.1))
  have hF : Continuous F := hf.comp (continuous_talCons continuous_snd continuous_fst)
  have hG : Continuous G :=
    hg.comp (continuous_talCons continuous_snd (p.cont.comp continuous_fst))
  obtain ⟨q,hq,_,hLeft,hRight,hDeriv,hPush⟩ :=
    exists_talentiLine hR hS F G hF hG (fun _ ↦ hf' _) (fun _ ↦ hg' _)
  let T (x : Coordinates (n+1)) := talCons (q (talTail x,x 0)) (p.T (talTail x))
  have hT : Continuous T :=
    continuous_talCons (hq.comp (continuous_talTail.prodMk (continuous_apply 0)))
      (p.cont.comp continuous_talTail)
  let d (x : Coordinates (n+1)) :=
    f x / talMarg R f (talTail x) * talMarg S g (p.T (talTail x)) / g (T x)
  have hm := talMarg_pos hR hf hf'
  have hk := talMarg_pos hS hg hg'
  have hd : Continuous d :=
    ((hf.div ((continuous_talMarg hR hf).comp continuous_talTail)
      (fun x ↦ (hm _).ne')).mul ((continuous_talMarg hS hg).comp
        (p.cont.comp continuous_talTail))).div (hg.comp hT) (fun x ↦ (hg' _).ne')
  have hdp (x) : 0 < d x :=
    div_pos (mul_pos (div_pos (hf' _) (hm _)) (hk _)) (hg' _)
  let D : Fin (n+1) → Coordinates (n+1) → ℝ :=
    Fin.cons d (fun i x ↦ p.D i (talTail x))
  refine ⟨⟨T,D,hT,?_,?_,talentiTransport_push hS hf hg hg' p q hq hPush⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [D,Fin.cons_zero]
      refine ⟨(continuous_apply 0).comp hT,hd,hdp,?_,?_,?_⟩
      · intro x
        simp only [T,talCons_zero,talTail_update_zero,update_self,hLeft]
      · intro x
        simp only [T,talCons_zero,talTail_update_zero,update_self,hRight]
      · intro x t ht
        have hrec : talCons t (talTail x) = update x 0 t := by
          simpa only [update_self,talTail_update_zero] using talCons_tail (update x 0 t)
        simpa only [T,d,F,G,talMarg,talCons_zero,talTail_update_zero,update_self,hrec] using
          hDeriv (talTail x) t ht
    | succ i =>
      have h := p.diag i
      simp only [D,Fin.cons_succ]
      refine ⟨(continuous_apply i.succ).comp hT,h.contD.comp continuous_talTail,
        fun x ↦ h.pos _,?_,?_,?_⟩
      · intro x
        simpa only [T,talCons_succ,talTail_update_succ] using h.left (talTail x)
      · intro x
        simpa only [T,talCons_succ,talTail_update_succ] using h.right (talTail x)
      · intro x t ht
        simpa only [T,talCons_succ,talTail_update_succ] using h.deriv (talTail x) t ht
  · intro x
    rw [Fin.prod_univ_succ]
    simp only [D,Fin.cons_zero,Fin.cons_succ]
    rw [p.jac (talTail x),← talentiCube_marginal R hf,← talentiCube_marginal S hg]
    unfold d
    have hCancel (a b c d A B : ℝ) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hA : 0 < A) :
        a / b * c / d * (B / A * b / c) = B / A * a / d := by
      field_simp
      ring
    exact hCancel _ _ _ _ _ _ (hm _) (hk _) (hg' _) (talentiCube_integral_pos hR hf hf')

/-- Knothe–Rosenblatt transport on boxes in arbitrary finite dimension. -/
theorem exists_talentiTransport {n : ℕ} {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (f g : Coordinates n → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ x, 0 < f x) (hg' : ∀ x, 0 < g x) :
    Nonempty (TalentiTransport R S f g) := by
  induction n with
  | zero => exact talentiTransport_zero f g hf' hg'
  | succ n ih =>
    obtain ⟨p⟩ := ih (talMarg R f) (talMarg S g)
      (continuous_talMarg hR hf) (continuous_talMarg hS hg)
      (talMarg_pos hR hf hf') (talMarg_pos hS hg hg')
    exact talentiTransport_step hR hS hf hg hf' hg' p

end FixedMass
