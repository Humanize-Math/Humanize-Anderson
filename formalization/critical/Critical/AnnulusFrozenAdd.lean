import Critical.AnnulusFrozenSum

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenAddInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {F G : Tape → ℝ} {a' b' r' : ℝ}

theorem RawMajor.norm (h : RawMajor W ρ p F a b r) :
    RawMajor W ρ p (fun x => ‖F x‖) a b r :=
  h.major h.1.norm (.of_forall fun _ => (norm_norm _).le)

theorem RawMajor.pad (h : RawMajor W ρ p F a b r) (hp : p ≠ 0)
    (hm : Measurable G) (hg : Bound (tapeLaw W) p G r') :
    RawMajor W ρ p (fun x => F x + G x) a b (r+r') := by
  obtain ⟨hf,ha,Λ,m,π,Z,R,u,v,w,l,h₁,h₂,hR,hi⟩ := h
  refine ⟨hf.add hm,ha,Λ,m,π,Z,fun z => ‖R z‖+‖G z‖,u.norm.add hm.norm,
    v,w,l,h₁,h₂,hR.norm.add hg.norm hp,?_⟩
  filter_upwards [hi] with z hz
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add hz (le_refl _))

theorem RawMajor.add (h : RawMajor W ρ p F a b r) (hp : p ≠ 0)
    (g : RawMajor W ρ p G a' b' r') :
    RawMajor W ρ p (fun z => F z + G z) (2*max a a') (2*max b b') (r+r') := by
  obtain ⟨hf,ha,Λ,m,π,X,R,u,hX,hx,l,h₁,h₂,hR,hi⟩ := h
  obtain ⟨hg,ha',Δ,n,τ,Y,S,v,hY,hy,k,h₁',h₂',hS,hj⟩ := g
  letI : MeasurableSpace Λ := m
  letI : MeasurableSpace Δ := n
  have hm := tags_meas hX hY
  have ht := Bound.sections (F := fun u : Tape × Λ => X u.2 u.1)
    (ρ := (π : Measure Λ)) (μ := tapeLaw W) hp ha (hX.comp measurable_swap).aestronglyMeasurable h₁
  have hv := Bound.sections (F := fun u : Tape × Δ => Y u.2 u.1)
    (ρ := (τ : Measure Δ)) (μ := tapeLaw W) hp ha' (hY.comp measurable_swap).aestronglyMeasurable h₁'
  refine ⟨hf.add hg,mul_nonneg (by norm_num) (le_max_of_le_left ha),Λ ⊕ Δ,inferInstance,
    fair π τ,tags X Y,fun z => ‖R z‖+‖S z‖,u.norm.add v.norm,hm,?_,?_,
    tag_bound h₁ h₁',tag_bound h₂ h₂',hR.norm.add hS.norm hp,?_⟩
  · intro i z
    apply mul_nonneg (by norm_num)
    cases i with
    | inl i => exact hx i z
    | inr i => exact hy i z
  · intro i
    cases i with
    | inl i =>
      obtain ⟨x,ho⟩ := l i
      exact ⟨x,fun u v he => congrArg (2 * ·) (ho u v he)⟩
    | inr i =>
      obtain ⟨x,ho⟩ := k i
      exact ⟨x,fun u v he => congrArg (2 * ·) (ho u v he)⟩
  filter_upwards [hi,hj,(ht.integral hp).prod_right_ae,(hv.integral hp).prod_right_ae]
    with z h₃ h₄ ht' hv'
  rw [integral_tags z π τ hm ht' hv',Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (norm_add_le _ _).trans ((add_le_add h₃ h₄).trans_eq (add_add_add_comm _ _ _ _))

end Pieces
end Critical.Tangent.Even
