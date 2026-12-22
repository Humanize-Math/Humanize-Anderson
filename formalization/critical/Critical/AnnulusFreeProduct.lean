import Critical.AnnulusFreeControl

/-! Translating either endpoint together with the local stencil keeps
the total square mass fixed.  Each estimate holds before averaging in
the offset and for two distinct physical probe centres. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {n L : ℕ} [NeZero n] {r D : ℝ} {x y : Cell n → ℂ}

def pair (r : ℝ) (x y : Cell n → ℂ) := entry ((1/(n:ℝ))^2/r^2) x y
def moved (f : Cell n → ℝ) (a i : Cell n) := f (i+a)

theorem Controlled.plain (hx : Controlled r x D) (hy : Controlled r y D) :
    Cost (pair r x y) (D^2) := by
  rw [sq]
  exact product _ hx.size.bound hy.size.square

theorem Controlled.rows (hx : Controlled r x D) (hy : Controlled r y D) (a : Cell n) :
    Cost (moved (pair r x y) a) (D^2) := by
  have he := Equiv.sum_comp (Equiv.addRight a) (fun i => (pair r x y i)^2)
  exact he.trans_le (hx.plain hy)

theorem Controlled.first_difference (hx : Controlled r x D) (hy : Controlled r y D)
    (hr : 0 < r) (hd : 0 ≤ D) (a : Cell n) :
    Cost (moved (pair r x y) a - pair r x y) (2*D^2 * relative r a) := by
  rw [show 2*D^2 * relative r a = 2*D*(D*relative r a) by ring]
  exact move hx.size hy.size (hx.first a) (hy.first a) hd
    (mul_nonneg hd (div_nonneg (norm_nonneg _) hr.le))

theorem Controlled.curvature (hx : Controlled r x D) (hy : Controlled r y D)
    (hd : 0 ≤ D) (hm : 4*L ≤ n) (k : Step L) :
    Cost (fun i => FreeSum.second hm (pair r x y) i k) (2*D^2 * relative r (offset hm k)^2) := by
  let a := offset hm k
  have hp := hx.first (-a)
  have hq := hy.first (-a)
  rw [relative_neg] at hp hq
  rw [show 2*D^2 * relative r (offset hm k)^2 =
    D*(D*relative r a^2)+(D*relative r a)^2 by dsimp only [a]; ring]
  exact bend hx.size hy.size (hx.first a) (hy.first a) hp hq
    (hx.second a) (hy.second a) hd (by positivity)

theorem relative_offset (hm : 4*L ≤ n) (hr : 0 < r) (k : Step L) :
    relative r (offset hm k) ≤ (2*L:ℝ)/n/r := by
  rw [relative,offset_center]
  apply div_le_div_of_nonneg_right _ hr.le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let d := (k i).2
  have hd : (d.val:ℝ) < L := by exact_mod_cast d.isLt
  have h : |(if (k i).1 then (d.val:ℝ)+L else -((d.val:ℝ)+L))/n| ≤ 2*L/(n:ℝ) := by
    rw [abs_div,abs_of_nonneg hn.le]
    apply div_le_div_of_nonneg_right _ hn.le
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      linarith
    · rw [abs_neg,abs_of_nonneg (by positivity)]
      linarith
  have he : (2:ℝ)*L/(n:ℝ) ≤ |(1:ℝ)|/2 := by
    rw [abs_one,div_le_div_iff₀ hn (by norm_num)]
    linarith only [show (4:ℝ)*L ≤ n by exact_mod_cast hm]
  exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (h.trans he)).trans_le h

end Critical.Tangent.FreeSum.Weight
