import Critical.TransitArcScalarFinite
import Critical.TransitArcScalarTwice
import Critical.TransitArcLoopSquare

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {ι : Type} [Fintype ι]
variable {s r y A D : ℝ}
open Shield.Alarm.Mass (radiusTime pos)
open Warm (leg leg_pos)
open Feed (Rising Each relativeJumps)

variable {tick fee : ℕ → ℝ}  {i m : ℕ}
local notation "n" => Fintype.card ι

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}



open Warm (veil shade)
open Feed (triangle variation plain route₄)

theorem tube_two (s : ℝ) (k l : I) :
    tube s ![k,l] ![l,k] = shade s k * shade s l := by
  rw [tube,Fin.prod_univ_two]
  change leg s k*leg s l*(leg s l*leg s k) = _
  unfold shade
  ring

theorem tube_three (s : ℝ) (k l j : I) :
    tube s ![l,k,j] ![k,j,l] = veil s k l j := by
  rw [tube,Fin.prod_univ_three]
  change leg s l*leg s k*(leg s k*leg s j)*(leg s j*leg s l) = _
  unfold veil shade
  ring

theorem tube_four (s : ℝ) (k l j i : I) :
    tube s ![k,l,j,i] ![l,j,i,k] = veil s k l j * shade s i := by
  rw [tube,Fin.prod_univ_four]
  change leg s k*leg s l*(leg s l*leg s j)*(leg s j*leg s i)*(leg s i*leg s k) = _
  unfold veil shade
  ring

variable [IsProbabilityMeasure μ] {Y : ℕ → ℝ → Channels Ω}
    {H g T t : ℝ} {a : ℕ}

theorem third_ring (k l j : I)
    (h : Improved μ Y ![l,k,j] ![k,j,l] H g T r a t) :
    let V := Y a t
    let s := radiusTime t
    veil s k l j * ‖triangle μ V k l j‖ ≤ s * grow (H^3*g^4) (H*g^3) r t ∧
    veil s k l j * ‖variation μ V k l j‖ ≤ s * grow (H^3*(T*g^3)) (H*T*g^2) r t := by
  have hw : width (radiusTime t) 3 = radiusTime t := by
    have hu := pos t
    unfold width
    field_simp
    ring
  simp only [Improved,tube_three,Fintype.card_fin,hw,basic,marked,raw_three,linear_three] at h
  exact h

theorem fourth_ring (k l j i : I)
    (h : Fourth μ Y ![k,l,j,i] ![l,j,i,k] H g T r a t) :
    let V := Y a t
    let s := radiusTime t
    veil s k l j * shade s i *
        ‖fourth μ (V k l).value (V l j).value (V j i).value (V i k).value‖ ≤
      s^2 * fourthLimit H g (g^4) r t ∧
    veil s k l j * shade s i * ‖route₄ μ V k l j i‖ ≤
      s^2 * fourthLimit H g (T*g^3) r t := by
  have hw : width (radiusTime t) 4 = radiusTime t^2 := by
    have hu := pos t
    unfold width
    field_simp
    ring
  simp only [Fourth,tube_four,hw,basic,marked,raw_four,linear_four] at h
  exact h

end Critical.Tangent.Cubic.Ordered
