import PAM4D.TaggedEntry

/-!
# Singleton attachments of the tagged covariance

The one-slot daughter has one relative endpoint and the two-slot daughter
has three. Their free relative translation is integrated with the true
massive heat connector before taking the zero mode.
-/

open Filter MeasureTheory

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- The left daughter contains the first exterior endpoint, anchored at
zero. This is its other endpoint in the slot being joined. -/
def taggedSingletonPort4 (meanOnRight : Bool) (u : PAMTorus L) (w : Fin 3 → PAMTorus L) :
    PAMTorus L :=
  if meanOnRight then w 0 else u

/-- Relative exterior order is the remaining endpoint of the joined slot,
then the two endpoints of the untouched slot. The right daughter's first
endpoint is at `ζ`. -/
def taggedSingletonExterior4 (meanOnRight : Bool) (u : PAMTorus L)
    (w : Fin 3 → PAMTorus L) (ζ : PAMTorus L) : Fin 3 → PAMTorus L :=
  if meanOnRight then ![ζ + u, w 1, w 2] else fun j => ζ + w j

/-- Test the anchored singleton contraction against an exterior test.
The arbitrary relative reference measures also allow diagonal inputs. -/
def taggedAnchoredSingleton4 (μ : Measure (PAMTorus L)) (ν : Measure (Fin 3 → PAMTorus L))
    (F H : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ) (meanOnRight : Bool)
    (ψ : (Fin 3 → PAMTorus L) → ℂ) : ℂ :=
  ∫ u, ∫ w, F u * (∫ ζ, H (taggedSingletonPort4 meanOnRight u w - ζ) *
    ψ (taggedSingletonExterior4 meanOnRight u w ζ)) * G w ∂ν ∂μ

/-- Haar translation replaces the absolute attachment coordinate by the
displacement from the true left internal endpoint. The remaining endpoint
coordinates are unchanged by this change of integration variable. -/
theorem taggedAnchoredSingleton4_displacement (μ : Measure (PAMTorus L))
    (ν : Measure (Fin 3 → PAMTorus L)) (F H : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ)
    (heven : ∀ d, H (-d) = H d) (meanOnRight : Bool) (ψ : (Fin 3 → PAMTorus L) → ℂ) :
    taggedAnchoredSingleton4 μ ν F H G meanOnRight ψ =
      ∫ u, ∫ w, F u * (∫ d, H d *
        ψ (taggedSingletonExterior4 meanOnRight u w (taggedSingletonPort4 meanOnRight u w + d))) *
        G w ∂ν ∂μ := by
  unfold taggedAnchoredSingleton4
  apply integral_congr_ae
  refine .of_forall fun u => integral_congr_ae (.of_forall fun w => ?_)
  let a := taggedSingletonPort4 meanOnRight u w
  let f (z : PAMTorus L) := H (a - z) * ψ (taggedSingletonExterior4 meanOnRight u w z)
  have hmp : MeasurePreserving (MeasurableEquiv.addLeft a) volume volume :=
    volume_preserving_pi fun j => measurePreserving_add_left volume (a j)
  have h := hmp.integral_comp' f
  change (∫ d, f (a + d)) = ∫ z, f z at h
  change F u * (∫ z, f z) * G w = _
  rw [← h]
  congr 2
  apply integral_congr_ae
  refine .of_forall fun d => ?_
  change H (a - (a + d)) * ψ (taggedSingletonExterior4 meanOnRight u w (a + d)) = _
  rw [show a - (a + d) = -d by abel, heven]

/-- The tested zero mode evaluates the three independent masses with
their original physical normalizations. This applies to both orientations. -/
theorem taggedAnchoredSingleton4_mass (μ : Measure (PAMTorus L))
    (ν : Measure (Fin 3 → PAMTorus L)) (F H : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ)
    (heven : ∀ d, H (-d) = H d) (meanOnRight : Bool) :
    taggedAnchoredSingleton4 μ ν F H G meanOnRight (fun _ => 1) =
      (∫ u, F u ∂μ) * (∫ d, H d) * (∫ w, G w ∂ν) := by
  rw [taggedAnchoredSingleton4_displacement μ ν F H G heven]
  simp only [mul_one, integral_const_mul, integral_mul_const, mul_assoc]

/-- The massive connector in the two-tag scalar derivative, including the
scale factor from the spatial kernel flow. -/
def taggedSingletonHeat4 (s : ℝ) (m : ℂ) (d : PAMTorus L) : ℂ :=
  (2 * s : ℝ) * Complex.exp (-m * (s : ℂ)) * (compactTorusHeat4 L s d : ℂ)

/-- Each orientation contributes exactly twice the normalized one-slot
mass times the covariance mass, with the physical mass exponential. -/
theorem taggedAnchoredSingleton4_heat_mass {s : ℝ} (hs : 0 < s) (m : ℂ)
    (μ : Measure (PAMTorus L)) (ν : Measure (Fin 3 → PAMTorus L))
    (F : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ) (meanOnRight : Bool) :
    taggedAnchoredSingleton4 μ ν F (taggedSingletonHeat4 s m) G meanOnRight (fun _ => 1) =
      Complex.exp (-m * (s : ℂ)) * (2 * ((s : ℂ) * (∫ u, F u ∂μ)) * (∫ w, G w ∂ν)) := by
  have hEven (d : PAMTorus L) : taggedSingletonHeat4 s m (-d) = taggedSingletonHeat4 s m d := by
    simp only [taggedSingletonHeat4, compactTorusHeat4_even]
  rw [taggedAnchoredSingleton4_mass μ ν F _ G hEven]
  unfold taggedSingletonHeat4
  rw [integral_const_mul, integral_complex_ofReal, compactTorusHeat4_mass L hs]
  push_cast
  ring

/-- The two anchored singleton terms give the coefficient four in
`projectedSplit`, with the same massive multiplier as the connector. -/
theorem taggedAnchoredSingleton4_scalarDerivative {s : ℝ} (hs : 0 < s) (m : ℂ)
    (μ : Measure (PAMTorus L)) (ν : Measure (Fin 3 → PAMTorus L))
    (F : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ) :
    let a := (s : ℂ) * (∫ u, F u ∂μ)
    let b := ∫ w, G w ∂ν
    taggedAnchoredSingleton4 μ ν F (taggedSingletonHeat4 s m) G false (fun _ => 1) +
      taggedAnchoredSingleton4 μ ν F (taggedSingletonHeat4 s m) G true (fun _ => 1) =
      Complex.exp (-m * (s : ℂ)) *
        (projectedSplit 0 0 (0 : ℂ) b a) := by
  dsimp only
  rw [taggedAnchoredSingleton4_heat_mass hs m μ ν F G false,
    taggedAnchoredSingleton4_heat_mass hs m μ ν F G true]
  simp [projectedSplit, Algebra.smul_def]
  ring

end PAM4D
