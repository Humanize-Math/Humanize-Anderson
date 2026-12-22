import Critical.CollarTape

/-! No change in the clipping on a good line segment. It suffices
to discard the original clipping event at half the height. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable {φ : UnitTorusMollifier} {z : UnitTorus} {R w : ℝ}

theorem clear_bounds {f : FieldSample} (hB : 0 ≤ B) (hc : Clear i B f) (x : UnitTorus) :
    |coupling i.strength i.ε * (f x).re| ≤ B/i.ε^2 := by
  let g := coupling i.strength i.ε * (f x).re
  have he := congrArg (fun u : FieldSample => (u x).re) hc
  change max (-B/i.ε^2) (min (B/i.ε^2) g) = g at he
  rw [neg_div] at he
  have hh := (le_max_left _ _).trans_eq he
  exact abs_le.mpr ⟨hh,he.ge.trans (max_le
    (neg_le_self (div_nonneg hB (sq_nonneg _))) (min_le_left _ _))⟩

theorem clear_of_bounds {f : FieldSample}
    (h : ∀ x, |coupling i.strength i.ε * (f x).re| ≤ B/i.ε^2) : Clear i B f := by
  ext x
  let g := coupling i.strength i.ε * (f x).re
  change ((max (-B/i.ε^2) (min (B/i.ε^2) g):ℝ):ℂ) = (g:ℂ)
  rw [neg_div,min_eq_right (abs_le.mp (h x)).2,max_eq_right (abs_le.mp (h x)).1]

theorem profile_size (q : Response φ i.positive z R w)
    (hg : coupling i.strength i.ε ≤ 1) (x : UnitTorus) :
    |coupling i.strength i.ε * (φ.coordinateProfile i.positive (direction z R w) x).re| ≤
      (w^2)⁻¹ := by
  have hp : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  rw [q.profile,Complex.ofReal_re,inv_pow,abs_of_nonneg
    (mul_nonneg hp.le (mul_nonneg (by positivity) (q.interval x).1))]
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (q.interval x).1) hg).trans
    (mul_le_of_le_one_right (by positivity) (q.interval x).2)

theorem profile_support (q : Response φ i.positive z R w) (hR : 0 < R)
    (x : UnitTorus) (h : 17*R ≤ dist x z) :
    φ.coordinateProfile i.positive (direction z R w) x = 0 := by
  rw [q.profile,q.outer _ (by linarith only [h,hR]),mul_zero,Complex.ofReal_zero]

theorem clear_segment (q : Response φ i.positive z R w)
    (hg : coupling i.strength i.ε ≤ 1) {f y : FieldSample} {u h : ℝ}
    (hB : 0 < B) (hv : Clear i (B/2) f) (hy : y = f + (u:ℂ) • φ.coordinateProfile i.positive (direction z R w))
    (hu : u ∈ Set.Icc (0:ℝ) h) (hh : h*(w^2)⁻¹ ≤ (B/2)/i.ε^2) : Clear i B y := by
  apply clear_of_bounds
  intro x
  let g := coupling i.strength i.ε
  let e := φ.coordinateProfile i.positive (direction z R w)
  have he : g*(y x).re = g*(f x).re + u*(g*(e x).re) := by
    rw [hy,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold e
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul u,abs_of_nonneg hu.1]
  have hb := (mul_le_mul hu.2 (profile_size i q hg x) (abs_nonneg _) (hu.1.trans hu.2)).trans hh
  exact (add_le_add (clear_bounds i _ (by positivity) hv x) hb).trans_eq (by ring)

end Critical.Shield.Method
