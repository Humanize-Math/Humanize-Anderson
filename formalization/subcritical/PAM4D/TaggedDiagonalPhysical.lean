import PAM4D.TaggedDiagonalSmoothing
import PAM4D.TaggedMixed22Contraction
import PAM4D.TaggedRawProfileDerivative

/-!
# Exact six-endpoint binary attachment of the real diagonal profiles
-/

open Function MeasureTheory Finset
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- Three surviving endpoints of the left daughter: the central left
endpoint followed by the two endpoints of the unsplit left slot. -/
def taggedThirdLeftExterior4 (q : Fin 3) (flip : Bool) (x : Fin 6 → PAMTorus L) : Fin 3 → PAMTorus L :=
  if q = 0 then if flip then ![x 0,x 4,x 5] else ![x 0,x 2,x 3]
  else if q = 1 then if flip then ![x 2,x 4,x 5] else ![x 2,x 0,x 1]
  else if flip then ![x 4,x 2,x 3] else ![x 4,x 0,x 1]

/-- Three surviving endpoints of the right daughter in the same split. -/
def taggedThirdRightExterior4 (q : Fin 3) (flip : Bool) (x : Fin 6 → PAMTorus L) : Fin 3 → PAMTorus L :=
  if q = 0 then if flip then ![x 1,x 2,x 3] else ![x 1,x 4,x 5]
  else if q = 1 then if flip then ![x 3,x 0,x 1] else ![x 3,x 4,x 5]
  else if flip then ![x 5,x 0,x 1] else ![x 5,x 2,x 3]

set_option maxHeartbeats 1400000 in
private theorem taggedThirdExteriorHeatFactors4 (t : ℝ) (q : Fin 3) (flip : Bool) (x : Fin 6 → PAMTorus L)
    (a b : PAMTorus L) :
    taggedSlotHeatFactors4 t (taggedThirdLeftExterior4 q flip x) a *
      taggedSlotHeatFactors4 t (taggedThirdRightExterior4 q flip x) b =
    ∏ j, (compactTorusHeat4 L t (x j - taggedSplitEndpoints4 q flip (fun _ => a,fun _ => b) j) : ℂ) := by
  fin_cases q <;> cases flip <;>
    simp [taggedSlotHeatFactors4, Fin.prod_univ_succ, taggedThirdLeftExterior4,
      taggedThirdRightExterior4, taggedSplitEndpoints4, taggedSplitSlots4] <;>
    ring

omit [Fact (0 < L)] in
private theorem taggedThirdExteriorRelative4 (q : Fin 3) (flip : Bool) (d : PAMTorus L) (j : Fin 5) :
    taggedThirdRelativePlacement d q flip j =
      taggedSplitEndpoints4 q flip (fun _ => 0,fun _ => d) j.succ -
        taggedSplitEndpoints4 q flip (fun _ => 0,fun _ => d) 0 := by
  fin_cases q <;> cases flip <;> fin_cases j <;> rfl

omit [Fact (0 < L)] in
private theorem taggedThirdExteriorAdd4 (q : Fin 3) (flip : Bool) (a d : PAMTorus L) (j : Fin 6) :
    taggedSplitEndpoints4 q flip (fun _ => a,fun _ => a + d) j =
      a + taggedSplitEndpoints4 q flip (fun _ => 0,fun _ => d) j := by
  fin_cases q <;> cases flip <;> fin_cases j <;> first | rfl | exact (add_zero _).symm

private theorem taggedThirdExteriorHeatIntegral4 (t : ℝ) (q : Fin 3) (flip : Bool)
    (z : Fin 5 → PAMTorus L) (d : PAMTorus L) :
    (∫ a : PAMTorus L,
      taggedSlotHeatFactors4 t (taggedThirdLeftExterior4 q flip (Fin.cons 0 z)) a *
        taggedSlotHeatFactors4 t (taggedThirdRightExterior4 q flip (Fin.cons 0 z)) (a+d)) =
      (compactDiagonalProfile4 L t (z - taggedThirdRelativePlacement d q flip) : ℂ) := by
  let x : Fin 6 → PAMTorus L := Fin.cons 0 z
  let w := taggedSplitEndpoints4 q flip (fun _ => 0,fun _ => d)
  let x' : Fin 6 → PAMTorus L := fun j => x j - w j
  have hKernel (a : PAMTorus L) :
      taggedSlotHeatFactors4 t (taggedThirdLeftExterior4 q flip x) a *
        taggedSlotHeatFactors4 t (taggedThirdRightExterior4 q flip x) (a+d) =
        ∏ j, (compactTorusHeat4 L t (x' j - a) : ℂ) := by
    rw [taggedThirdExteriorHeatFactors4]
    apply Finset.prod_congr rfl
    intro j _
    rw [taggedThirdExteriorAdd4]
    have he : x j - (a + w j) = x' j - a := by dsimp [x']; abel
    rw [he]
  simp_rw [← show x = Fin.cons 0 z from rfl, hKernel]
  have hp := compactTorusHeat4_measurable L t
  have hM : Measurable (fun q : Fin 6 → PAMTorus L =>
      ∏ j, (compactTorusHeat4 L t (x' j - q j) : ℂ)) :=
    Finset.measurable_prod _ fun j _ => Complex.continuous_ofReal.measurable.comp <|
      hp.comp (measurable_const.sub (measurable_pi_apply j))
  have hm : Measurable (fun a (_ : Fin 6) => a : PAMTorus L → Fin 6 → PAMTorus L) :=
    measurable_pi_lambda _ fun _ => measurable_id
  have h := compactEndpointMeasureSmoothing4_fullDiagonal L t x'
  simp only [compactEndpointMeasureSmoothing4, mul_one, compactFullDiagonal4] at h
  rw [integral_map hm.aemeasurable hM.aestronglyMeasurable] at h
  refine h.trans ?_
  congr 2
  funext j
  change (z j - w j.succ) - (0 - w 0) = z j - taggedThirdRelativePlacement d q flip j
  rw [taggedThirdExteriorRelative4]
  change _ = z j - (w j.succ - w 0)
  abel

/-- The physical short-clock product of diagonal covariance daughters
is exactly the smoothed leading third profile in anchored coordinates.
The incident mass contributes only the physical factor `exp (-m*r²)`.
-/
theorem taggedDiagonalDaughters4_short_eq_anchored {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (hr : 0 < r) (m : ℂ) (q : Fin 3) (flip : Bool) (z : Fin 5 → PAMTorus L) :
    (∫ p : PAMTorus L × PAMTorus L, taggedMixed22Head4 δ r m (p.1-p.2) *
      (taggedDiagonalDaughter4 (δ*r^2) (taggedThirdLeftExterior4 q flip (Fin.cons 0 z)) p.1 *
       taggedDiagonalDaughter4 (δ*r^2) (taggedThirdRightExterior4 q flip (Fin.cons 0 z)) p.2)
        ∂(volume.prod volume)) =
      (2*r^2 : ℝ) * Complex.exp (-m * (r^2 : ℝ)) *
        (taggedThirdSmoothedPlacement L (δ*r^2) (compactTorusHeat4 L (r^2)) q flip z : ℂ) := by
  let X := PAMTorus L
  let t := δ*r^2
  let c : ℂ := (2*r^2 : ℝ) * Complex.exp (-m * (r^2 : ℝ))
  let R := r^2
  let B (a : X) := taggedSlotHeatFactors4 t (taggedThirdLeftExterior4 q flip (Fin.cons 0 z)) a
  let C (b : X) := taggedSlotHeatFactors4 t (taggedThirdRightExterior4 q flip (Fin.cons 0 z)) b
  let p (d : X) := (compactTorusHeat4 L R d : ℂ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hθ : 0 < (1-2*δ)*r^2 := mul_pos (by linarith) (by positivity)
  have hMove := taggedDiagonalDaughters4_move_smoothing ht hθ c
    (taggedThirdLeftExterior4 q flip (Fin.cons 0 z)) (taggedThirdRightExterior4 q flip (Fin.cons 0 z))
  rw [show (1-2*δ)*r^2 + 2*t = R by dsimp [t,R]; ring] at hMove
  change _ = c * _
  refine hMove.trans ?_
  change (∫ y : X × X, c * p (y.1-y.2) * (B y.1 * C y.2) ∂(volume.prod volume)) = _
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  have hp : Continuous p := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous (by positivity : 0 < R))
  have hB : Continuous B := taggedSlotHeatFactors4_continuous ht _
  have hC : Continuous C := taggedSlotHeatFactors4_continuous ht _
  have hF : Continuous (fun y : X × X => p (y.1-y.2) * (B y.1 * C y.2)) :=
    (hp.comp (continuous_fst.sub continuous_snd)).mul ((hB.comp continuous_fst).mul (hC.comp continuous_snd))
  rw [integral_prod _ (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hShift (a : X) : (∫ b : X, p (a-b) * (B a * C b)) = ∫ d : X, p d * (B a * C (a+d)) := by
    rw [← integral_add_right_eq_self (fun b : X => p (a-b) * (B a * C b)) a]
    apply integral_congr_ae
    exact .of_forall fun d => by
      change p (a-(d+a)) * (B a * C (d+a)) = p d * (B a * C (a+d))
      rw [show a - (d+a) = -d by abel, add_comm d a]
      dsimp only [p]
      rw [compactTorusHeat4_even L R d]
  simp_rw [hShift]
  have hF' : Continuous (fun y : X × X => p y.2 * (B y.1 * C (y.1+y.2))) :=
    (hp.comp continuous_snd).mul ((hB.comp continuous_fst).mul (hC.comp (continuous_fst.add continuous_snd)))
  rw [integral_integral_swap (hF'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [taggedThirdSmoothedPlacement, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine .of_forall fun d => ?_
  change (∫ a : X, p d * (B a * C (a+d))) = _
  rw [integral_const_mul]
  dsimp only [B,C]
  rw [taggedThirdExteriorHeatIntegral4]
  simp only [p, t, R, Complex.ofReal_mul, mul_comm]

/-- The leading diagonal-diagonal binary source uses exactly the tested
logarithmic derivative of the raw free profile, followed by exterior
heat smoothing and the incident massive time factor. -/
theorem taggedDiagonalDaughters4_short_eq_rawDerivative {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (hr : 0 < r) (m : ℂ) (q : Fin 3) (flip : Bool) (z : Fin 5 → PAMTorus L) :
    (∫ p : PAMTorus L × PAMTorus L, taggedMixed22Head4 δ r m (p.1-p.2) *
      (taggedDiagonalDaughter4 (δ*r^2) (taggedThirdLeftExterior4 q flip (Fin.cons 0 z)) p.1 *
       taggedDiagonalDaughter4 (δ*r^2) (taggedThirdRightExterior4 q flip (Fin.cons 0 z)) p.2)
        ∂(volume.prod volume)) =
      Complex.exp (-m * (r^2 : ℝ)) *
        (((∫ w, compactDiagonalProfile4 L (δ*r^2) (z-w) ∂taggedFreeThirdRawDerivative4 (r^2) q flip) : ℝ) : ℂ) := by
  rw [taggedDiagonalDaughters4_short_eq_anchored hδ hδh hr m q flip z]
  have hK : Measurable (taggedFreeThirdHeatDensity4 (L := L) (r^2)) :=
    ((compactTorusHeat4_measurable L (r^2)).const_mul _).real_toNNReal
  rw [taggedFreeThirdRawDerivative4, taggedThirdAnchoredRawMeasure4_smooth _ hK]
  have hScale : taggedThirdSmoothedPlacement L (δ*r^2)
      (fun d => (taggedFreeThirdHeatDensity4 (r^2) d : ℝ)) q flip z =
      (2*r^2) * taggedThirdSmoothedPlacement L (δ*r^2) (compactTorusHeat4 L (r^2)) q flip z := by
    unfold taggedThirdSmoothedPlacement
    simp only [taggedFreeThirdHeatDensity4_coe (by positivity : 0 ≤ r^2), ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun _ => by ring
  rw [hScale, Complex.ofReal_mul]
  push_cast
  ring

end PAM4D
