import Critical.AnnulusBallPieces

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
local instance annulusFrozenPiecesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

theorem mono (h : Pieces W ρ p X a b r) {a' b' r' : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (hr : r ≤ r') : Pieces W ρ p X a' b' r' := by
  obtain ⟨Λ,m,π,Z,R,hZ,hz,hl,h₁,h₂,hR,he⟩ := h
  exact ⟨Λ,m,π,Z,R,hZ,hz,hl,fun t => (h₁ t).mono ha,
    fun t => (h₂ t).mono hb,hR.mono hr,he⟩

theorem major (h : Pieces W ρ p X a b r)
    (hy : ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ ‖X z‖) : Pieces W ρ p Y a b r := by
  obtain ⟨Λ,m,π,Z,R,hZ,hz,hl,h₁,h₂,hR,he⟩ := h
  exact ⟨Λ,m,π,Z,R,hZ,hz,hl,h₁,h₂,hR,(hy.and he).mono fun _ hz => hz.1.trans hz.2⟩

theorem bounded_mul (h : Pieces W ρ p X a b r)
    (hy : ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ 1) :
    Pieces W ρ p (fun z => Y z*X z) a b r := by
  refine h.major (hy.mono ?_)
  intro z hz
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz

theorem scale (h : Pieces W ρ p X a b r) (c : ℝ) :
    Pieces W ρ p (fun z => c*X z) (‖c‖*a) (‖c‖*b) (‖c‖*r) := by
  obtain ⟨Λ,m,π,Z,R,hZ,hz,hl,h₁,h₂,hR,he⟩ := h
  letI : MeasurableSpace Λ := m
  have hc : ‖‖c‖‖ = ‖c‖ := Real.norm_of_nonneg (norm_nonneg c)
  refine ⟨Λ,m,π,fun t z => ‖c‖*Z t z,fun z => ‖c‖*R z,measurable_const.mul hZ,
    fun t z => mul_nonneg (norm_nonneg _) (hz t z),?_,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := hl t
    exact ⟨x,measurable_const.mul hx⟩
  · intro t
    simpa only [smul_eq_mul,hc] using (h₁ t).scale ‖c‖
  · intro t
    simpa only [smul_eq_mul,hc] using (h₂ t).scale ‖c‖
  · simpa only [smul_eq_mul,hc] using hR.scale ‖c‖
  filter_upwards [he] with z h
  rw [norm_mul,integral_const_mul,←mul_add]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem bound (h : Pieces W ρ p X a b r) (hp : p ≠ 0)
    (hm : AEStronglyMeasurable X ν₀) : Bound ν₀ p X (a+r) := by
  obtain ⟨Λ,m,π,Z,R,hZ,_,_,h₁,_,hR,he⟩ := h
  letI : MeasurableSpace Λ := m
  haveI : IsProbabilityMeasure (π : Measure Λ) := inferInstance
  have hΛ : Nonempty Λ := by
    by_contra ht
    have hu : (Set.univ : Set Λ) = ∅ := Set.Subset.antisymm
      (fun t _ => (ht ⟨t⟩).elim) (Set.empty_subset _)
    exact one_ne_zero ((measure_univ (μ := (π : Measure Λ))).symm.trans (by rw [hu,measure_empty]))
  letI : Nonempty Λ := hΛ
  have hu := Bound.sections (F := fun u : (ℕ → Ω) × Λ => Z u.2 u.1)
    (ρ := (π : Measure Λ)) hp (h₁ (Classical.arbitrary Λ)).pos
    (hZ.comp measurable_swap).aestronglyMeasurable h₁
  exact ((hu.avg hp).add hR hp).major hm (he.mono fun _ hz => hz.trans (le_abs_self _))

theorem center (h : Pieces W ρ p X a b r) (hp : p ≠ 0)
    (hm : AEStronglyMeasurable X ν₀) :
    Pieces W ρ p (fun z => X z - ∫ t, X t ∂ν₀) (2*a) (2*b) (2*r) := by
  have hi := (h.bound hp hm).integral hp
  obtain ⟨Λ,m,π,Z,R,hZ,hz,hl,h₁,h₂,hR,he⟩ := h
  letI : MeasurableSpace Λ := m
  have hΛ : Nonempty Λ := by
    by_contra ht
    have hu : (Set.univ : Set Λ) = ∅ := Set.Subset.antisymm
      (fun t _ => (ht ⟨t⟩).elim) (Set.empty_subset _)
    exact one_ne_zero ((measure_univ (μ := (π : Measure Λ))).symm.trans (by rw [hu,measure_empty]))
  letI : Nonempty Λ := hΛ
  let G (t : Λ) := ∫ z, Z t z ∂ν₀
  let S := ∫ z, R z ∂ν₀
  let T (u : (ℕ → Ω) × Λ) := Z u.2 u.1
  have hu := Bound.sections (F := T) (ρ := (π : Measure Λ)) hp
    (h₁ (Classical.arbitrary Λ)).pos (hZ.comp measurable_swap).aestronglyMeasurable h₁
  have ht := hu.integral hp
  have hh : ‖∫ z, X z ∂ν₀‖ ≤ (∫ t, G t ∂(π : Measure Λ)) + S := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm
      (ht.integral_prod_left.add (hR.integral hp)) he).trans_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add ht.integral_prod_left (hR.integral hp),← integral_prod _ ht,integral_prod_symm T ht]
  rw [two_mul,two_mul,two_mul]
  have hG : Measurable G := hZ.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨Λ,m,π,fun t z => Z t z + G t,fun z => R z + S,hZ.add (hG.comp measurable_fst),
    fun t z => add_nonneg (hz t z) (integral_nonneg (hz t)),?_,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := hl t
    exact ⟨x,hx.add measurable_const⟩
  · exact fun t => (h₁ t).add (Bound.constant ((h₁ t).mean hp)) hp
  · have hp' : 2*p ≠ 0 := by omega
    exact fun t => (h₂ t).add (Bound.constant ((h₂ t).mean hp')) hp'
  · exact hR.add (Bound.constant (hR.mean hp)) hp
  filter_upwards [he,ht.prod_right_ae] with z hZ hT
  rw [integral_add hT ht.integral_prod_right]
  exact (norm_sub_le _ _).trans ((add_le_add hZ hh).trans_eq (add_add_add_comm _ _ _ _))

end Pieces
end Critical.Tangent.Even
