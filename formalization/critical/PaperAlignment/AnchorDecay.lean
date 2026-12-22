import PaperAlignment.AnchorFar
import PaperAlignment.AnchorCutoff

/-! Integrate the sum of the signed insertions. Each term needs only one
long-distance estimate or a local approximation on two separated families. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {r γ B C ε g H : ℝ}
local notation "I" => Fin (n+1)
local notation "k" => ((n+1:ℕ):ℝ≥0∞)

def localError (C γ ε r u : ℝ) := C * Real.exp (-(γ * (u/r))) + ε

def Supported (P : Measure Ω) (z : Relative (n+1)) (X : I → Ω → ℂ) (B C γ ε r : ℝ) : Prop :=
  (∀ i, AEStronglyMeasurable (X i) P) ∧ (∀ i, eLpNorm (X i) k P ≤ ENNReal.ofReal B) ∧
  ∀ u : ℝ, 0 < u → localError C γ ε r u ≤ B →
    (∀ i, u < dist (pairs z i).1 (pairs z i).2 →
      eLpNorm (X i) k P ≤ ENNReal.ofReal (localError C γ ε r u)) ∧
    ∀ L, Split z u L → LocalSplit P X B (localError C γ ε r u) L

theorem single_decay (z : Relative (n+1)) (X : I → Ω → ℂ)
    (hB : 0 ≤ B) (hC : B ≤ C) (hε : 0 ≤ ε)
    (h : Supported P z X B C γ ε r) :
    ‖uvOrderedCumulant P X‖ ≤ gapPrice n B *
      localError C (γ/gapFactor n) ε r (uvVertexDiameter (Fin.cons 0 z)) := by
  let d := uvVertexDiameter (Fin.cons 0 z)
  let u := d/gapFactor n
  let e := localError C γ ε r u
  have he : localError C (γ/gapFactor n) ε r (uvVertexDiameter (Fin.cons 0 z)) = e := by
    unfold e u d localError
    rw [show γ/gapFactor n * (uvVertexDiameter (Fin.cons 0 z)/r) =
      γ * (uvVertexDiameter (Fin.cons 0 z)/gapFactor n/r) by ring]
  rw [he]
  by_cases hb : B ≤ e
  · have hm := mixed_bound X (fun _ => B) (fun _ => hB) h.1 (P:=P) (by rw [Fintype.card_fin]; exact h.2.1)
    refine hm.trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ]
    refine le_trans (b:=gapPrice n B * B) ?_ (mul_le_mul_of_nonneg_left hb (gapPrice_nonneg hB))
    have hw := cumulantWeightSum_nonneg (Fin (n+1))
    rw [gapPrice,add_mul,add_mul,add_mul,one_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  have hc := hB.trans hC
  have h₀ : 0 ≤ e := by unfold e localError; positivity
  have hd : 0 < d := by
    refine lt_of_le_of_ne (uvVertexDiameter_nonneg _) ?_
    intro hzero
    apply hb
    simpa only [e,localError,u,←hzero,zero_div,mul_zero,neg_zero,Real.exp_zero,mul_one] using
      hC.trans (le_add_of_nonneg_right hε)
  have hu : 0 < u := div_pos hd (gapFactor_pos n)
  have hgap : gapFactor n*u ≤ d := by
    rw [show u = d/gapFactor n from rfl, mul_div_cancel₀ _ (gapFactor_pos n).ne']
  have hs := h.2.2 u hu (le_of_not_ge hb)
  exact split_bound z X h₀ (le_of_not_ge hb) hu hgap h.1 h.2.1 hs.1 hs.2

def expanded (r : ℝ) (V : Kernel Ω) := ((r^6:ℝ):ℂ) • V
def insertion (r : ℝ) (V T : Kernel Ω) (z : Relative (n+1)) (i : I) :=
  update (expanded r V ∘ pairs z) i (expanded r T (pairs z i))

theorem marked_decay (V T : Kernel Ω) (z : Relative (n+1))
    (hB : 0 ≤ B) (hC : B ≤ C) (hε : 0 ≤ ε)
    (h : ∀ i, Supported P z (insertion r V T z i) B C γ ε r) :
    ‖normalized (n+1) r (variation P V T) z‖ ≤
      ((n+1:ℕ):ℝ)*gapPrice n B *
        localError C (γ/gapFactor n) ε r (uvVertexDiameter (Fin.cons 0 z)) := by
  rw [dimensionless,← variation_eq]
  unfold variation
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    single_decay z _ hB hC hε (h i))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end Critical.Tangent.Anchored
end
