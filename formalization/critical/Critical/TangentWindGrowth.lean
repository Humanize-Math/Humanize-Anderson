import Critical.OriginMatrixSymbols
import Critical.TangentFourthShape

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth.Wind
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovWindGrowthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "X" => PAM4D.Coordinates 4
variable {n p q : ℕ} {a b c r s w : ℝ} {f g : X → ℝ} {Q G : KineticMatrix}

def weight (x : X) := 1+squareSum x
def variation (v : X) : ℝ := ∑ i, |v i|
def Step (v : X) (f g : X → ℝ) :=
  ∀ x : X, HasDerivAt (fun t : ℝ => f (x+t • v)) (g x) 0

theorem unit (x : X) : 1 ≤ weight x := le_add_of_nonneg_right (squareSum_nonneg x)
theorem pos (x : X) : 0 < weight x := zero_lt_one.trans_le (unit x)
theorem nn (v : X) : 0 ≤ variation v := Finset.sum_nonneg fun _ _ => abs_nonneg _

variable {v : X} {h k : X → ℝ}

theorem Step.add (hf : Step v f g) (hh : Step v h k) :
    Step v (fun x => f x+h x) (fun x => g x+k x) := fun x => (hf x).add (hh x)

theorem Step.mul (hf : Step v f g) (hh : Step v h k) :
    Step v (fun x => f x*h x) (fun x => g x*h x+f x*k x) := by
  intro x
  simpa only [zero_smul,add_zero] using (hf x).mul (hh x)

theorem Step.scale (hf : Step v f g) (b : ℝ) :
    Step v (fun x => b*f x) (fun x => b*g x) := fun x => (hf x).const_mul b

def Growth (p : ℕ) : ℕ → ℝ → (X → ℝ) → Prop
  | 0, c, f => 0 ≤ c ∧ ∀ x, |f x| ≤ c*weight x^p
  | n+1, c, f => (0 ≤ c ∧ ∀ x, |f x| ≤ c*weight x^p) ∧
      ∀ v, ∃ g, Step v f g ∧ Growth p n (c*variation v) g

namespace Growth

theorem base (h : Growth p n c f) : 0 ≤ c ∧ ∀ x, |f x| ≤ c*weight x^p := by
  cases n
  · exact h
  · exact h.1

theorem derivative (h : Growth p (n+1) c f) (v : X) :
    ∃ g, Step v f g ∧ Growth p n (c*variation v) g := h.2 v

theorem lower (h : Growth p (n+1) c f) : Growth p n c f := by
  induction n generalizing f c with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1,fun v => ?_⟩
    obtain ⟨g,hg,hg'⟩ := h.derivative v
    exact ⟨g,hg,ih hg'⟩

theorem mono (h : Growth p n c f) (hab : c ≤ b) (hp : p ≤ q) :
    Growth q n b f := by
  have hb (x : X) : |f x| ≤ b*weight x^q :=
    (h.base.2 x).trans (mul_le_mul hab (pow_le_pow_right₀ (unit x) hp)
      (pow_nonneg (pos x).le _) (h.base.1.trans hab))
  induction n generalizing f c b with
  | zero => exact ⟨h.base.1.trans hab,hb⟩
  | succ n ih =>
    refine ⟨⟨h.base.1.trans hab,hb⟩,fun v => ?_⟩
    obtain ⟨g,hg,hg'⟩ := h.derivative v
    have hu := mul_le_mul_of_nonneg_right hab (nn v)
    exact ⟨g,hg,ih hg' hu (fun x => (hg'.base.2 x).trans (mul_le_mul hu
      (pow_le_pow_right₀ (unit x) hp) (pow_nonneg (pos x).le _) (hg'.base.1.trans hu)))⟩

theorem add (h : Growth p n a f) (k : Growth p n b g) :
    Growth p n (a+b) (fun x => f x+g x) := by
  induction n generalizing f g a b with
  | zero =>
    refine ⟨add_nonneg h.base.1 k.base.1,fun x => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.base.2 x) (k.base.2 x))
  | succ n ih =>
    refine ⟨(ih h.lower k.lower).base,fun v => ?_⟩
    obtain ⟨a',ha,ha'⟩ := h.derivative v
    obtain ⟨b',hb,hb'⟩ := k.derivative v
    rw [add_mul]
    exact ⟨_,ha.add hb,ih ha' hb'⟩

theorem scale (h : Growth p n a f) (c : ℝ) :
    Growth p n (|c| * a) (fun x => c*f x) := by
  induction n generalizing f a with
  | zero =>
    refine ⟨mul_nonneg (abs_nonneg _) h.base.1,fun x => ?_⟩
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.base.2 x) (abs_nonneg _)
  | succ n ih =>
    refine ⟨(ih h.lower).base,fun v => ?_⟩
    obtain ⟨g,hg,hg'⟩ := h.derivative v
    rw [mul_assoc]
    exact ⟨_,hg.scale c,ih hg'⟩

theorem mul (h : Growth p n a f) (k : Growth q n b g) :
    Growth (p+q) n (2^n*a*b) (fun x => f x*g x) := by
  induction n generalizing f g a b with
  | zero =>
    rw [pow_zero,one_mul]
    refine ⟨mul_nonneg h.base.1 k.base.1,fun x => ?_⟩
    rw [abs_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (h.base.2 x) (k.base.2 x) (abs_nonneg _)
      ((abs_nonneg _).trans (h.base.2 x))
  | succ n ih =>
    have hp : 2^n*a*b ≤ 2^(n+1)*a*b := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) h.base.1) k.base.1
    refine ⟨((ih h.lower k.lower).mono hp le_rfl).base,fun v => ?_⟩
    obtain ⟨a',ha,ha'⟩ := h.derivative v
    obtain ⟨b',hb,hb'⟩ := k.derivative v
    refine ⟨_,ha.mul hb,?_⟩
    exact ((ih ha' k.lower).add (ih h.lower hb')).mono (by rw [pow_succ]; exact le_of_eq (by ring)) le_rfl

end Growth

end Critical.TwoLoop.Return.Difference.Fourth.Wind
