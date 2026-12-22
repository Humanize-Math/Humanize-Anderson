import Critical.TransitArcReplayEnvelope

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayNormalizeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayNormalizeSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

def replayRead (p : Cover w) (i : Fin p.n)
    (d d' : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u : ℝ) (z : Ω) :=
  u⁻¹*(Drop.cellRead p d' t (a+u • L) i z-Drop.cellRead p d t a i z)

def replayJump (p : Cover w) (i : Fin p.n)
    (d e d' e' : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u : ℝ) (z : Ω) :=
  u⁻¹*(Drop.tile p (fun _ => d') (fun _ => e') 0 t (a+u • L) i z -
    Drop.tile p (fun _ => d) (fun _ => e) 0 t a i z)

private theorem replay_factor (hx : 256 ≤ X) (ht : 0 < t) (ha : ‖a‖ ≤ 1/8)
    (he : w^2 = t) (hi : 1/t ≤ X) :
    (refSum t a 0)^2/w^2 ≤ 4*X^3 := by
  have hp : 0 < X := lt_of_lt_of_le (by norm_num) hx
  have h₀ : refSymbol a 0 = 1 := by
    simp [refSymbol,matrixSymbol,matrixForm,periodicFrequency]
  have hb : refSum t a 0 ≤ 2*X := by
    rw [refSum,refShift,h₀]
    rw [one_div] at hi
    linarith only [hx,(correctionSymbol_le_inv_time ht zero_lt_one).trans hi]
  rw [he,← mul_one_div]
  exact (mul_le_mul (pow_le_pow_left₀ (refSum_pos ht ha _).le hb 2) hi
    (by positivity) (sq_nonneg _)).trans_eq (by ring)

private theorem normalize_replay {U E : ℝ} (hx : 256 ≤ X) (hE : 0 ≤ E)
    (hs : 0 ≤ A) (ha : A ≤ 4*X^3) (hu : |U| ≤ 6*(X^25)^3*E) :
    |A*U| ≤ X^79*E := by
  have hp : 0 < X := lt_of_lt_of_le (by norm_num) hx
  rw [abs_mul,abs_of_nonneg hs]
  refine (mul_le_mul ha hu (abs_nonneg _) (by positivity)).trans ?_
  have h₀ : 24 ≤ X := le_trans (by norm_num) hx
  exact le_trans (b := 24*(X^78*E)) (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq (by ring))

theorem replay_normalize (h : ReplayPair d d' G G' a L w t δ B X u)
    (g : ReplayPair e e' G G' a L w t δ B X u)
    (b : ReplayRate δ B C κ) (hc : C ≤ X) (hw : w ≤ R/2)
    (hd : LocalMatch (d.V z) (d.V z') (p.center i) (R/2))
    (he : LocalMatch (e.V z) (e.V z') (p.center i) (R/2))
    (hd' : LocalMatch (d'.V z) (d'.V z') (p.center i) (R/2))
    (he' : LocalMatch (e'.V z) (e'.V z') (p.center i) (R/2))
    (hs : ∀ f, Inside f (p.center i) w → Inside (replayIncrement d e z f) (p.center i) (2*w))
    (hs' : ∀ f, Inside f (p.center i) w → Inside (replayIncrement d' e' z f) (p.center i) (2*w))
    (ht : w^2 = t) (hi : 1/t ≤ X) :
    let U := replayRead p i d d' a L t u
    let V := replayJump p i d e d' e' a L t u
    let F := replayTail κ R w
    |U z| ≤ X^79 ∧ |U z-U z'| ≤ X^79*F ∧
    |V z| ≤ X^79 ∧ |V z-V z'| ≤ X^79*F := by
  intro U V F
  have hp := h.pos
  have hF : 0 < F := replayTail_pos
  have h₀ : X^25 ≤ 6*(X^25)^3 := by
    have hu := pow_le_pow_right₀ h.one (show 25 ≤ 25*3 by decide)
    rw [pow_mul] at hu
    exact hu.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h₁ : 3*(X^25)^3 ≤ 6*(X^25)^3 :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hc' := replay_factor h.large h.safe.positive h.safe.small ht hi
  have hh {Y E : ℝ} (hE : 0 ≤ E) (hy : |Y| ≤ 6*(X^25)^3*E) :=
    normalize_replay h.large hE (by positivity) hc' hy
  obtain ⟨hu,hu',hv,hv'⟩ := replay_envelope h g b hc hw hd he hd' he' hs hs'
  have hu₀ := hh zero_le_one ((hu.trans h₀).trans (mul_one _).symm.le)
  have hv₀ := hh zero_le_one ((hv.trans h₁).trans (mul_one _).symm.le)
  rw [mul_one] at hu₀ hv₀
  have hu₁ := hh hF.le (hu'.trans (mul_le_mul_of_nonneg_right h₀ hF.le))
  have hv₁ := hh hF.le hv'
  have hU (v : Ω) : U v = (refSum t a 0)^2/w^2*replayColumn p i d d' a L t u v := by
    rw [show U v = _ from replay_read p i d d' a L t u v,replayColumn,div_mul_eq_mul_div]
  have hV (v : Ω) : V v = -((refSum t a 0)^2/w^2*replayTerms p i d e d' e' a L t u v) := by
    rw [show V v = _ from replay_tile p i d e d' e' a L t u v,neg_div,div_mul_eq_mul_div]
  rw [hU,hU,hV,hV,neg_sub_neg,abs_neg,abs_sub_comm (_ * replayTerms _ _ _ _ _ _ _ _ _ _ z'),
    ← mul_sub,← mul_sub]
  exact ⟨hu₀,hu₁,hv₀,hv₁⟩

end Critical.LinearFlow.Meter
