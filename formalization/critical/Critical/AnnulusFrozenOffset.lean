import Critical.AnnulusFrozenAllowance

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
local instance annulusFrozenOffsetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

namespace Allowance
variable {Γ : Type} [MeasurableSpace Γ] {F : Γ → (ℕ → Ω) → ℝ} {δ ε : ℝ}

omit [MeasurableSpace Γ] in
theorem finite {n : ℕ} (T : Fin n → Γ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw' : ∑ i, w i = 1) (hp : p ≠ 0)
    (hs : ∀ t, Allowance W ρ p (F t) a b r δ) :
    Allowance W ρ p (fun z => ∑ i, w i * F (T i) z) a b r δ := by
  choose Z D hZ hD hz using fun i => hs (T i)
  let G (i : Fin n) (x : Tape) := w i * ‖Z i x‖
  let R (i : Fin n) (x : ℕ → Ω) := w i * ‖D i x‖
  have hh := weighted hp Finset.univ w G (fun i _ => hw i)
    (fun i _ => (hZ i).norm.scale (hw i))
  simp only [hw',one_mul] at hh
  have hR : Bound ν₀ p (fun z => ∑ i, R i z) δ := by
    have hu := Bound.sum (μ:=ν₀) hp (T:=R) (C:=fun i => w i*δ) Finset.univ
      (fun i _ => by simpa only [smul_eq_mul,Real.norm_of_nonneg (hw i)]
        using (hD i).norm.scale (w i))
    simpa only [← Finset.sum_mul,hw',one_mul] using hu
  refine ⟨_,_,hh,hR,?_⟩
  filter_upwards [ae_all_iff.mpr hz] with z hq
  refine (norm_sum_le _ _).trans (le_trans ?_
    (add_le_add ((le_abs_self _).trans (Real.norm_eq_abs _).ge)
      ((le_abs_self _).trans (Real.norm_eq_abs _).ge)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,Real.norm_of_nonneg (hw i)]
  simpa only [mul_add,G,R] using mul_le_mul_of_nonneg_left (hq i) (hw i)

theorem close (hp : p ≠ 0) (h : Allowance W ρ p X a b r δ)
    (he : Bound ν₀ p (fun z => Y z-X z) ε) : Allowance W ρ p Y a b r (δ+ε) := by
  obtain ⟨G,D,hG,hD,hh⟩ := h
  refine ⟨G,_,hG,hD.norm.add he.norm hp,?_⟩
  filter_upwards [hh] with z hz
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),← add_assoc]
  refine le_trans ?_ (add_le_add hz le_rfl)
  simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_assoc] using norm_add_le (X z) (Y z-X z)

/-- Offset integration uses only the actual jointly measurable family.
The local decompositions may be chosen separately for each offset. -/
theorem offsets [StandardBorelSpace Ω] (ν : Measure Γ) [IsProbabilityMeasure ν]
    (hp : p ≠ 0) (hm : Measurable (Function.uncurry F)) (he : 0 < ε)
    (hs : ∀ t, Allowance W ρ p (F t) a b r δ) :
    Allowance W ρ p (fun z => ∫ t, F t z ∂ν) a b r (δ+ε) := by
  have hb (t) := (hs t).bound hp (hm.comp measurable_prodMk_left)
  obtain ⟨n,T,w,hw,hw',hd⟩ := Bound.convex_average ν hp hm hb he
  exact close hp (finite T w hw hw' hp hs) hd

end Allowance

end Pieces
end Critical.Tangent.Even
