import Critical.AnnulusFreePairedPrice
import Critical.TangentSlotAvg

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Finset Metric
open scoped ENNReal FixedMass InnerProductSpace
local instance whirlThirdBallPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {Ω : Type} [m : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {x : UnitTorus} {N θ ε : ℝ} {v : View n N θ}



open Even Even.Pieces

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
theorem rms_le {X : Ω → ℝ} {a : ℝ} (h : Bound μ 2 X a) : rms μ X ≤ a := by
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal h.pos)
  simpa only [Nat.cast_ofNat] using h.upper

theorem ball_residual {x y : UnitTorus} {X : Ω → ℝ} (r : Regions UnitTorus μ)
    (hs : ∀ U, r.info U ≤ m) (h : MemLp X 2 μ) :
    rms μ (X-shortProjection r x y X) ≤
      rms (Twin.law μ (hs (ball x (dist x y/3)))) (fun p => X p.1-X p.2) := by
  let h₀ := hs (ball x (dist x y/3))
  let ν := Twin.law μ h₀
  let Z := fun p : Ω × Ω => X p.1-X p.2
  have ha : MemLp Z 2 ν :=
    (h.comp_measurePreserving (Twin.first μ h₀)).sub
      (h.comp_measurePreserving (Twin.second μ h₀))
  have he : Bound ν 2 Z (rms ν Z) :=
    ⟨ENNReal.toReal_nonneg,ha.1,by
      rw [rms,ENNReal.ofReal_toReal ha.2.ne]
      norm_num⟩
  exact rms_le (Twin.residual (hm:=h₀) he (by decide)
    (h.integrable (by norm_num)))

omit [NeZero n] in
theorem PairTest.of_refresh {r : Regions UnitTorus μ} (hs : ∀ U, r.info U ≤ m)
    {F G : Cell n → Ω → ℝ} (hf : ∀ i, MemLp (F i) 2 μ)
    (hg : ∀ j, MemLp (G j) 2 μ)
    {κ B R : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hR : B * decayPrice hκ + (n:ℝ)^4*R ≤ ε)
    (hh : ∀ i j, let L := dist (tile x i) (tile x j)/3
                  let a := Twin.law μ (hs (ball (tile x i) L))
                  let b := Twin.law μ (hs (ball (tile x j) L))
                  rms a (fun p => F i p.1-F i p.2)*rms μ (G j) +
                    rms μ (recentre μ (F i))*rms b (fun p => G j p.1-G j p.2) ≤
                    B*Real.exp (-κ * separation x i j) + R) : PairTest r x F G ε := by
  refine ⟨hf,hg,κ,hκ,B,R,hB,hR,?_⟩
  intro i j
  let X := recentre μ (F i)
  have hm : MemLp X 2 μ := (hf i).sub (memLp_const _)
  have hu : rms μ (shortProjection r (tile x i) (tile x j) X) ≤ rms μ X := by
    have ha : Bound μ 2 X (rms μ X) :=
      ⟨ENNReal.toReal_nonneg,hm.1,by
        rw [rms,ENNReal.ofReal_toReal hm.2.ne]
        norm_num⟩
    exact rms_le (Twin.saved ha (by decide) (hs _))
  have hx := ball_residual (x:=tile x i) (y:=tile x j) r hs hm
  have hy := ball_residual (x:=tile x j) (y:=tile x i) r hs (hg j)
  refine (add_le_add (mul_le_mul_of_nonneg_right hx ENNReal.toReal_nonneg)
    (mul_le_mul hu hy ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
  have hd : (fun p : Ω × Ω => X p.1-X p.2) = fun p => F i p.1-F i p.2 := by
    funext p
    simp only [X,recentre,sub_sub_sub_cancel_right]
  rw [hd,dist_comm (tile x j)]
  exact hh i j

end Critical.Tangent.FreeSum
