import Critical.LoopMatchedMode
import Critical.TangentFourthPair

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthModeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

variable {m : UnitTorusMollifier} {g w : ℝ} {f : I → ℝ}

theorem reflected (h : ModesAt m ε τ Q g w) (ds : List I) (x : I) :
    HasSum (fun k => K Q τ k *
      iter (ds.map Neg.neg) (shift (-x) (covarianceJet m ε g w)) k)
      (iter ds (mode m ε τ Q g w) x) := by
  have he (f : I → ℝ) (d : I) (s : List I) (k : I) :
      iter s (diff d f) k = iter s f (k+d) - iter s f k := by
    induction s generalizing d f k with
    | nil => rfl
    | cons l s ih =>
      rw [iter,iter,show diff l (diff d f) = diff d (diff l f) by
        funext j
        simp only [diff,add_right_comm j l d]
        ring]
      exact ih _ _ _
  induction ds generalizing x with
  | nil =>
    refine ((Equiv.addRight (-x)).hasSum_iff.mpr (h.jet x)).congr_fun ?_
    intro k
    simp [shift,iter,K]
  | cons d ds ih =>
    rw [iter,he]
    refine ((ih (x+d)).sub (ih x)).congr_fun ?_
    intro k
    simp only [List.map_cons,iter,he]
    rw [← mul_sub]
    congr 1
    have hh (s : List I) (f : I → ℝ) (k : I) :
        iter s (shift (-x) f) (k + -d) = iter s (shift (-(x+d)) f) k := by
      induction s generalizing k f with
      | nil =>
        simp only [iter,shift]
        congr 1
        abel
      | cons l s ih =>
        rw [iter,iter,he,he,add_right_comm k (-d) l,ih,ih]
    rw [hh]

theorem formula {u v : UnitTorusMollifier}
    (hs : ∀ x, velocity m x = C * (u.φ x-v.φ x)) (ε g w : ℝ) (p : I) :
    shift p (covarianceJet m ε g w) =
    fun k => 2*g^2*C * tensor (shift p (amplitude m ε)) (shift p (amplitude u ε)) k +
      (-(2*g^2*C)) * tensor (shift p (amplitude m ε)) (shift p (amplitude v ε)) k +
      w * tensor (shift p (amplitude m ε)) (shift p (amplitude m ε)) k := by
  funext k
  simp only [shift,covarianceJet,change,covariance,flow,real_spectrum,tensor,amplitude,
    transformChange_eq m hs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
    zero_mul,sub_zero]
  ring

theorem tariff_map (ds : List I) : tariff (ds.map Neg.neg) = tariff ds := by
  simp [tariff,Function.comp_def,cost_neg]

theorem mode_fourth (m : UnitTorusMollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε τ g w : ℝ} {Q : KineticMatrix},
      0 < ε → ε ≤ 1 → 0 < τ → matrixCube Q (1/8) → ModesAt m ε τ Q g w →
      ∀ ds : List I, ds.length = 4 → ∀ x : I,
        |iter ds (mode m ε τ Q g w) x| ≤ C * (g^2+|w|) * ε^2 * tariff ds := by
  obtain ⟨u,v,c,hc,hs⟩ := signed m
  let R := max m.radius (max u.radius v.radius)
  let D := max (height m) (max (height u) (height v))
  have hd : 0 ≤ D := le_trans (by unfold height; positivity) (le_max_left (height m) _)
  have hz := Stay.traceMass_nonneg
  refine ⟨(2*R)^4*(D+Stay.traceMass)*(4*c+1),by positivity,?_⟩
  intro ε τ g w Q hp hu ht hQ h ds hn x
  have hm := (amplitude_shape m hp hu (le_max_left _ (max u.radius v.radius))
    (le_max_left _ (max (height u) (height v)))).shift (-x)
  have ha := (amplitude_shape u hp hu (le_max_of_le_right (le_max_left _ _) : u.radius ≤ R)
    (le_max_of_le_right (le_max_left _ _) : height u ≤ D)).shift (-x)
  have hb := (amplitude_shape v hp hu (le_max_of_le_right (le_max_right _ _) : v.radius ≤ R)
    (le_max_of_le_right (le_max_right _ _) : height v ≤ D)).shift (-x)
  apply le_of_tendsto' ((reflected h ds x).abs)
  intro s
  rw [formula hs]
  simp only [iter_add,iter_scale]
  let ls := ds.map Neg.neg
  have hz' := (((Shape.advance hp ht hQ ls hm ha).scale (2*g^2*c)).add
    ((Shape.advance hp ht hQ ls hm hb).scale (-(2*g^2*c)))).add
    ((Shape.advance hp ht hQ ls hm hm).scale w)
  refine (hz' s).trans ?_
  simp only [ls,List.length_map,hn,tariff_map,abs_neg,abs_of_nonneg
    (by positivity : 0 ≤ 2*g^2*c),one_mul,mul_one]
  have hi : 0 ≤ tariff ds := tariff_nonneg ds
  have he : 4*g^2*c+|w| ≤ (4*c+1)*(g^2+|w|) := by
    nlinarith only [sq_nonneg g,mul_nonneg hc.le (abs_nonneg w)]
  change 2*g^2*c*((2*ε*R)^4*tariff ds*((D+Stay.traceMass)/ε^2)) +
    2*g^2*c*((2*ε*R)^4*tariff ds*((D+Stay.traceMass)/ε^2)) +
    |w| *((2*ε*R)^4*tariff ds*((D+Stay.traceMass)/ε^2)) ≤ _
  convert mul_le_mul_of_nonneg_left he
    (show 0 ≤ (2*R)^4*(D+Stay.traceMass)*ε^2*tariff ds by positivity) using 1
  · field_simp
    ring
  · ring

end Critical.TwoLoop.Return.Difference.Fourth

