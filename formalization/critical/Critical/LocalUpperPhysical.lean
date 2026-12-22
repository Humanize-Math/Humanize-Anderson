import Critical.LocalMaskSimulation
import Critical.DecayFlow

/-! The estimates of the physical induction on *arbitrary* completions
of a finite field array. The microscopic clipping is pointwise and so
does not require any probability hypothesis on the completed fields. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {β N τ n : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem base_commutes (u : Tape j) (χ : C(UnitTorus,ℂ)) (f : UnitTorusL2) :
    (base i B c d j).V u (torusMultiplication χ f) =
      torusMultiplication χ ((base i B c d j).V u f) := by
  let V := clampedPotential B i.strength i.ε (u 0) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
  have he : torusMultiplication V * torusMultiplication χ =
      torusMultiplication χ * torusMultiplication V := by
    rw [torusMultiplication_mul_eq,torusMultiplication_mul_eq,mul_comm V χ]
  change (-torusMultiplication V) (torusMultiplication χ f) =
    torusMultiplication χ ((-torusMultiplication V) f)
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun he f)

theorem base_clipped {L : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (hm : |c-1| ≤ L/i.ε^2)
    (u : Tape j) : micro L B i * ‖(base i B c d j).V u‖ ≤ 1/8 := by
  have hh : ‖(base i B c d j).V u‖ ≤ |c-1| + B/i.ε^2 := by
    change ‖-initialEffectivePotential B i.strength i.ε (c-1) (u 0)‖ ≤ _
    rw [norm_neg,add_comm |c-1|]
    exact initialEffectivePotential_norm_le hb.le _ _ _
  exact (mul_le_mul_of_nonneg_left (hh.trans (add_le_add hm le_rfl))
    (micro_pos hl hb i).le).trans (micro_bound hl hb i)

theorem base_ref (k : ℕ) :
    (m.startAt i r B c d a hn j k).ref = d :=
  (m.replay r a j n).principal r hn (base i B c d j) k

variable {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem replay_geometry (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (u : Tape j) :
    let a := matrixHeat G hG
    let b := base i B c d j
    ((m.replay r a j n).flow r hn b).Geometry b u a := by
  intro a b
  exact Frozen.Basic.geometry m r hG hn b (m.replay r a j n)
    (jitter r j n) (fun _ _ => rfl) fit hg (base_commutes i B c d j) u

theorem replay_gap (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal d) (good : s.Good N n) (u : Tape j)
    (hc : τ*‖(base i B c d j).V u‖ ≤ 1/8) (k : ℕ) (hk : k < r.k) :
    let a := matrixHeat G hG
    Screen.Lower a (Screen.form ((m.startAt i r B c d a hn j k).A u))
      (r.t (k+1)) (10*s.δ) := by
  intro a
  let b := base i B c d j
  let f := (m.replay r a j n).flow r hn b
  let z := f.run b u hp hc good (m.replay_geometry i r B c d hn j hG fit hg u)
  have he : z.t k = r.t k := f.time b k
  exact z.evolution.at_radius hk.le (he.le.trans (r.step k hk).1)
    (by rw [he]; exact (r.drift k hk).2)

def heatCost := 64*Real.exp 4

theorem replay_cost (fit : Fits s N n m.width.B) (good : s.Good N n)
    (k : ℕ) (hk : k < r.k) (u : Tape j) :
    Decay.Prepared ((m.startAt i r B c d a hn j k).V u)
      (Real.sqrt (r.t (k+1))) heatCost := by
  let p := (m.replay r a j n).paint r hn (base i B c d j)
  let b := base i B c d j
  let w := Real.sqrt (r.t (k+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hn' : 2 ≤ n := by
    have hh := good.2.1.2.1.trans (mul_le_mul_of_nonneg_right s.small (sq_nonneg _))
    nlinarith only [hh,hn]
  have hi (l : ℕ) (hl : l ≤ k) :
      Decay.Prepared (((p.flow r hn).before b l).V u) w ((l:ℝ)*Decay.fee s.M n) := by
    induction l with
    | zero =>
      rw [Flow.before,Nat.cast_zero,zero_mul]
      exact Decay.Prepared.locality (fun ψ => base_commutes i B c d j u
        (unitTorusExponentialWeight ψ))
    | succ l ih =>
      have ht : r.t (l+1) ≤ 2*w^2 := by
        rw [show w^2 = r.t (k+1) from Real.sq_sqrt (r.pos _).le]
        exact (r.increasing hl (Nat.le_of_lt hk)).trans ((r.step k hk).1.trans
          (le_mul_of_one_le_left (r.pos _).le (by norm_num : (1:ℝ) ≤ 2)))
      rw [Nat.cast_succ,add_mul,one_mul]
      intro ψ κ g h₁
      exact Decay.Prepared.add (ih (Nat.le_of_succ_le hl))
        (Decay.layer p r hn b hn' hw l ht (fun _ => true) u) g h₁
  have hM := s.nonneg
  have hl := (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk.le).trans r.count)
    (show 0 ≤ 64*s.M/n^2 by positivity)).trans fit.loss
  have hv : 0 ≤ heatCost := by unfold heatCost; positivity
  have hcost : (k:ℝ)*Decay.fee s.M n ≤ heatCost :=
    le_trans (le_of_eq (by unfold Decay.fee heatCost; ring))
      (mul_le_of_le_one_right hv hl)
  intro ψ κ g h₁
  exact Decay.Prepared.mono (hi k le_rfl) hcost g h₁

end Method
end Critical.Shield
