import Critical.TransitArcScalarTube
import Critical.TransitArcScalarSource

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered


open Warm
variable {V : Channels Ω} {s : ℝ} {D E : ℕ → ℝ} {n : ℕ}

def width (s : ℝ) (n : ℕ) := s^n / s^2

theorem width_pos (hs : 0 < s) (n : ℕ) : 0 < width s n := by
  unfold width
  positivity

theorem width_succ (s : ℝ) (n : ℕ) : width s (n+1) = s * width s n := by
  rw [width,pow_succ,width]
  ring

theorem width_pair (hs : 0 < s) {l m n : ℕ} (h : l + m = n+1) :
    s * (width s l * width s m) = width s n := by
  rw [width,width,div_mul_div_comm,← pow_add,h,pow_succ,width]
  field_simp
  ring

structure Book (μ : Measure Ω) (V : Channels Ω) (s : ℝ) (n : ℕ) (D E : ℕ → ℝ) : Prop where
  plain : ∀ i, 0 ≤ D i
  marked : ∀ i, 0 ≤ E i
  read : ∀ {α : Type} [Fintype α] [DecidableEq α], 1 ≤ Fintype.card α →
    Fintype.card α ≤ n → ∀ p q : α → I,
    tube s p q * ‖raw μ (nodes V p q)‖ ≤ width s (Fintype.card α)*D (Fintype.card α) ∧
    tube s p q * ‖linear μ (nodes V p q)‖ ≤ width s (Fintype.card α)*E (Fintype.card α)

variable (p q : ι → I)

theorem Book.single [DecidableEq ι] (h : Book μ V s n D E) {S : Finset ι} (hd : S.card + 1 ≤ n) (l k : I) :
    let U := one (nodes V p q) (V l k) S
    let Z := tube s (put p l S) (put q k S)
    Z * ‖raw μ U‖ ≤ width s (S.card+1)*D (S.card+1) ∧
    Z * ‖linear μ U‖ ≤ width s (S.card+1)*E (S.card+1) := by
  have he : Fintype.card (Option S) = S.card+1 := by simp
  have hh := h.read (by rw [he]; omega) (by rwa [he]) (put p l S) (put q k S)
  have heq : nodes V (put p l S) (put q k S) = one (nodes V p q) (V l k) S := by
    funext j
    cases j <;> rfl
  rw [he,heq] at hh
  exact hh

variable [Fintype ι] (i : ι)

theorem order_erase : (hierarchyRemaining i).card + 1 = Fintype.card ι :=
  Finset.card_erase_add_one (Finset.mem_univ _)

theorem Book.double [DecidableEq ι] (h : Book μ V s (Fintype.card ι+1) D E) (k : I) :
    let U := two (nodes V p q) (V (p i) k) (V k (q i)) (hierarchyRemaining i)
    let Z := tube s p q * shade s k
    Z * ‖raw μ U‖ ≤ s*(width s (Fintype.card ι)*D (Fintype.card ι+1)) ∧
    Z * ‖linear μ U‖ ≤ s*(width s (Fintype.card ι)*E (Fintype.card ι+1)) := by
  let S := hierarchyRemaining i
  have he : Fintype.card (Option (Option S)) = Fintype.card ι+1 := by
    simp [S,order_erase]
  let f := more p (p i) k S
  let g := more q k (q i) S
  have hh := h.read (by rw [he]; omega) he.le f g
  have heq : nodes V f g = two (nodes V p q) (V (p i) k) (V k (q i)) S := by
    funext j
    rcases j with _|(_|j) <;> rfl
  rw [he,heq,show tube s f g = tube s p q * shade s k from tube_double _ _ _ _ _,
    width_succ,mul_assoc s,mul_assoc s] at hh
  exact hh

end Ordered
end Critical.Tangent.Cubic
