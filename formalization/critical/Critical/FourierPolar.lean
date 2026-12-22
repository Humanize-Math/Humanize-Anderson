import Critical.Polarization
import Critical.FourierForm

/-!
Real quadratic probes from mixed Fourier entries. Conjugation of a
function in the spatial variable conjugates and reverses its Fourier
coefficients. The real and imaginary parts below are taken in space,
so all four vectors satisfy the Fourier reality condition.
-/

noncomputable section
namespace Critical.FourierForm
open PAM4D FixedMass
open scoped ComplexConjugate FixedMass
set_option maxHeartbeats 600000

variable {a b : Grid 4 → ℂ}

def realPart (a : Grid 4 → ℂ) := (1/2 : ℂ) • (a + flip a)
def imagPart (a : Grid 4 → ℂ) := (-Complex.I/2 : ℂ) • (a - flip a)

theorem realPart_bounded (ha : Bounded a) : Bounded (realPart a) :=
  (ha.add ha.flip).smul _

theorem imagPart_bounded (ha : Bounded a) : Bounded (imagPart a) :=
  (ha.sub ha.flip).smul _

theorem realPart_flip (a : Grid 4 → ℂ) : flip (realPart a) = realPart a := by
  funext k
  simp [realPart,flip,smul_eq_mul,add_comm,map_ofNat]

theorem imagPart_flip (a : Grid 4 → ℂ) : flip (imagPart a) = imagPart a := by
  funext k
  simp [imagPart,flip,smul_eq_mul,map_ofNat]
  ring

/-- Two sums and two differences. This definition is independent
of both the kernel and its law. -/
def vectors (a b : Grid 4 → ℂ) : Fin 4 → Grid 4 → ℂ :=
  Polarization.vectors (realPart a) (realPart b) (imagPart a) (imagPart b)

theorem vectors_bounded (ha : Bounded a) (hb : Bounded b) (j : Fin 4) :
    Bounded (vectors a b j) := by
  unfold vectors Polarization.vectors
  split_ifs
  · exact (realPart_bounded ha).add (realPart_bounded hb)
  · exact (realPart_bounded ha).sub (realPart_bounded hb)
  · exact (imagPart_bounded ha).add (imagPart_bounded hb)
  · exact (imagPart_bounded ha).sub (imagPart_bounded hb)

theorem vectors_flip (a b : Grid 4 → ℂ) (j : Fin 4) : flip (vectors a b j) = vectors a b j := by
  apply Polarization.vector_fixed flip _ _ (realPart_flip a) (realPart_flip b)
    (imagPart_flip a) (imagPart_flip b) j
  · intro x y
    funext k
    simp [flip]
  · intro x y
    funext k
    simp [flip]

private theorem combine (x y z : ℂ) :
    (conj (1/2:ℂ) * ((1/2:ℂ) * ((x+y)+(z+conj x)))).re +
      (conj (-Complex.I/2) * ((-Complex.I/2) * ((x-y)-(z-conj x)))).re = x.re := by
  have hc : conj (-Complex.I/2) * (-Complex.I/2) = (1/4:ℂ) := by
    simp only [map_div₀,map_neg,Complex.conj_I,neg_neg,map_ofNat]
    linear_combination -(1/4:ℂ) * Complex.I_sq
  have hr : conj (1/2:ℂ) * (1/2:ℂ) = (1/4:ℂ) := by norm_num [map_ofNat]
  rw [← mul_assoc, ← mul_assoc (conj (-Complex.I/2)), hr, hc,
    show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num]
  simp only [Complex.re_ofReal_mul,Complex.add_re,Complex.sub_re,Complex.conj_re]
  ring

theorem mixed_parts (ha : Bounded a) (hb : Bounded b) {x : Fourier} (hx : RealSymmetric x) :
    (val a b x).re = (val (realPart a) (realPart b) x).re +
      (val (imagPart a) (imagPart b) x).re := by
  unfold realPart imagPart
  rw [smul_left,smul_right,smul_left,smul_right,
    add_left ha ha.flip (hb.add hb.flip), add_right ha hb hb.flip,
    add_right ha.flip hb hb.flip, sub_left ha ha.flip (hb.sub hb.flip),
    sub_right ha hb hb.flip, sub_right ha.flip hb hb.flip, flip_both a b hx]
  exact (combine _ _ _).symm

private theorem difference (ha : Bounded a) (hb : Bounded b)
    {x : Fourier} (hx : RealSymmetric x) :
    (val (a+b) (a+b) x).re - (val (a-b) (a-b) x).re = 4 * (val a b x).re := by
  rw [add_left ha hb (ha.add hb),add_right ha ha hb,add_right hb ha hb,
    sub_left ha hb (ha.sub hb),sub_right ha ha hb,sub_right hb ha hb,swap a b hx]
  simp only [Complex.add_re,Complex.sub_re,Complex.conj_re]
  ring

/-- Real part of the mixed probe, expressed by four real quadratic
tests. The same four vectors work for every real symmetric x. -/
theorem polarization (ha : Bounded a) (hb : Bounded b) {x : Fourier} (hx : RealSymmetric x) :
    (val a b x).re =
      Polarization.polar (fun j => (val (vectors a b j) (vectors a b j) x).re) := by
  refine (mixed_parts ha hb hx).trans ?_
  exact Polarization.pair_formula (fun c d => (val c d x).re)
    (realPart a) (realPart b) (imagPart a) (imagPart b)
    (difference (realPart_bounded ha) (realPart_bounded hb) hx)
    (difference (imagPart_bounded ha) (imagPart_bounded hb) hx)

end Critical.FourierForm
