import Critical.TransitBalanceCross
import Critical.TransitBalanceInitial

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance transitBalanceNormInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}


def Course.normAt (p : Course (Space Ω) m) (j : ℕ) (t : ℝ) (z : Space Ω) :=
  (cutoffGreenSymbol t 1)⁻¹^2 *
    ‖resolved (Local.op p.a ((p.pre j).A z) t) Readout.zeroMode‖^2

theorem Course.normAt_state {t δ : ℝ} {d : Kinetic} {z : Space Ω}
    (e : Medium p.a d t δ) (ht : 0 < t)
    {G : KineticMatrix} {hG : matrixCube G (1/8)} (hd : d.D = (matrixKinetic G hG).D)
    (ha : p.a = matrixHeat G hG) (he : (p.pre j).ref = d) (hu : e.U = (p.pre j).V z) :
    p.normAt j t z = ‖e.state unitVector‖^2 := by
  have ht' : diagonal p.a d t (Stay.wave 0) =
      ((1+correctionSymbol t 1 : ℝ):ℂ) • unitVector := by
    have hh := diagonal_unit hG (Real.sqrt_pos.mpr ht)
    rw [Real.sq_sqrt ht.le] at hh
    unfold diagonal at hh ⊢
    rw [ha,hd]
    exact hh
  have hi := snapshot_inverse (z := z) (p.pre j) e he hu
  have hx : ∃ T, IsDomainInverse (Local.op p.a ((p.pre j).A z) t) T := ⟨_,hi⟩
  have hr : resolved (Local.op p.a ((p.pre j).A z) t) = e.step.R := by
    rw [resolved,dif_pos hx]
    exact hx.choose_spec.unique hi
  have h₀ : (cutoffGreenSymbol t 1)⁻¹ = 1+correctionSymbol t 1 :=
    inv_eq_of_mul_eq_one_right (cutoffGreenSymbol_mul_regularized ht zero_lt_one)
  have hc : 0 ≤ 1+correctionSymbol t 1 :=
    add_nonneg zero_le_one (correctionSymbol_pos ht zero_lt_one).le
  rw [Course.normAt,hr,h₀,show e.state unitVector = _ from e.solve (Stay.wave 0),
    ht',map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc,mul_pow]
  rfl

theorem Course.normAt_final (p : Course (Space Ω) m) (P : ProbabilityMeasure Ω) :
    (∫ z, p.normAt p.r.k p.finalTime z ∂supply P) = p.massFactor P := by
  unfold normAt
  rw [integral_const_mul]
  rfl

namespace OffBall.Source.Mark
open Scan

theorem normAt_end (h : v.p.Origin W φ L B) :
    (∫ z, v.p.normAt v.j (v.p.r.t (v.j+1)) z ∂supply P) = zeroMode v 0 := by
  let r := full v
  let t := r.logRadius (v.j+1)
  have ht : radiusTime t = v.p.r.t (v.j+1) := r.time v.j.succ
  rw [← ht]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have hj : v.j ≤ r.k := le_rfl
  obtain ⟨p⟩ := r.exists_field h.regular hj (Set.right_mem_Icc.mpr (r.ordered _ hj)) z
  change _ = (⟪unitVector,Flux.field v v.j true t z unitVector⟫_ℂ).re
  rw [Flux.state_pair h p,← real_pair,real_inner_self_eq_norm_sq]
  obtain ⟨G,hG,hk,ha⟩ := h.reference v.j
  exact Course.normAt_state (Flux.medium p) (by rw [ht]; exact v.p.r.pos _) hk ha rfl rfl

end OffBall.Source.Mark

namespace Mass.LastPair
variable {N τ n : ℝ} {s : Seed.Setup β} {m : Method s} {i : Cutoff} {r : Mesh s N τ}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {hn : 0 < n}

theorem integrable_normSq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s)
    (b : Sample (Tape j)) (p : Tape j → CrossMedium s hG (crossRadius r j))
    (h : j < r.k) (hd : b.ref = matrixKinetic G hG) (he : ∀ u, (p u).U = b.V u) :
    Integrable (normSq (m := m) (i := i) W φ p) (supply P) := by
  have hm := (state_measurable b p hd he).comp (m.data_measurable W φ i r j)
  have ht : (crossRadius r j)^2 ≤ 1 := (Real.sq_sqrt (r.pos _).le).le.trans (r.unit _ h)
  have h₀ : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  refine (integrable_const ((2/(10*s.δ))^2)).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [normSq,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (OffBall.Source.Mark.state_constant _
    (Real.sqrt_pos.mpr (r.pos _)) ht h₀ (hG := hG) rfl rfl) _

end Mass.LastPair
end Critical.Shield.Alarm

