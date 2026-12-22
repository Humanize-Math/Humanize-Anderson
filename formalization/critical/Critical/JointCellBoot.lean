import Critical.PairPostComplete
import Critical.JointCellFirstCost
import Critical.JointCellStart
import Critical.JointScanRecord

/-! Initial payment on the true scalar and roughness ranges. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

open Force

theorem starting_size (ho : AdmissibleRecord W φ q m L B J a) (hn : 1 ≤ a.i.length) :
    ∃ c : ℝ, a.Born W φ (L+1) B c ∧ a.i.strength ≤ 2*Real.pi ∧
      |c-1| * a.i.ε^2 * Real.sqrt a.i.length ≤ |J| *(2*Real.pi)^2 := by
  obtain ⟨c,hc,h⟩ := ho.born
  let i := a.i
  have hs : i.strength ≤ 2*Real.pi := by
    have hu : ∀ a : Course (Space Ω) m, AdmissibleRecord W φ q m L B J a →
        a.i.strength ≤ 2*Real.pi := by
      intro a ha
      obtain ⟨N,p,_,_,_,_,_,_,_,_,rfl⟩ := ha
      exact p.size.strength
    exact hu _ ho
  refine ⟨c,hc,hs,?_⟩
  have ht : 1 ≤ Real.sqrt i.length := Real.one_le_sqrt.mpr hn
  have ht' := zero_lt_one.trans_le ht
  have h₁ : |c-1| * i.ε^2 ≤ |J| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne']
  exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) ht).trans
    (pow_le_pow_left₀ i.coupling_pos.le hs 2)) (abs_nonneg _)


theorem initial_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (J : ℝ)
    (hl : 0 ≤ L+1) (hb : 0 < B) (hm : m.Profiles) (hmv : MovingProbes m)
    {d f K : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ {j}, ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ η → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      (supply P).real {ω | z/8 < |s.initialDiff u v W φ ω|} ≤ 4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨A,hA,hp⟩ := Boot.initial_price_point W φ m (L+1) B hmv
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨H,γ,N₀,hH,hγ,ht⟩ := Boot.first_tape W φ m (L+1) B hm
  obtain ⟨C,hC,hh⟩ := at_origin W φ m hl hb hH hγ hA hK 8
  obtain ⟨η,hη,h⟩ := first_payment (μ := supply P) (zero_lt_one.trans_le hC) hf hd 8 16
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_ge_atTop N₀,
    eventually_ge_atTop (2*Real.pi),eventually_ge_atTop (2*(φ.radius+3))] with N h' hn hN hπ hε
  intro a ha ho j x hx s z hz he hu u v hsep
  subst N
  have hz' := (threshold hf hn).trans_le hz
  cases s with
  | mesh i hi hlo hup =>
    simp only [mesh_initial,abs_zero,not_lt.mpr (by positivity : 0 ≤ z/8),
      Set.setOf_false,measureReal_empty]
    positivity
  | initial h₀ =>
    let S : Course (Space Ω) m → Prop := fun _ => True
    let b : Visit (law P : Measure (Space Ω)) S :=
      ⟨a,trivial,0,ho.steps,(a.r.tiles 0).label 0,fun j h => (Nat.not_lt_zero _ h).elim⟩
    have heq : Boot.start b = a.r.logPoint 0 := by
      rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
      rfl
    have h₁ : Boot.start b ≤ x := heq.le.trans ((a.r.logPoint_mono (Nat.zero_le j)).trans hx.1)
    have h₂ : x - 20*Real.log a.i.length ≤ Boot.start b := by
      rw [heq]
      refine le_trans (le_of_eq ?_) h₀.le
      unfold fineTime
      rw [Real.log_mul (Real.rpow_pos_of_pos a.i.length_pos _).ne' (Real.exp_pos _).ne',
        Real.log_rpow a.i.length_pos,Real.log_exp]
      ring
    let w := Real.exp (Boot.start b)
    have hw := Real.exp_pos (Boot.start b)
    have hR := Real.exp_pos x
    have h₃ : w ≤ Real.exp x := Real.exp_le_exp.mpr h₁
    have h₄ : |Real.log (w/Real.exp x)| ≤ 20*Real.log a.i.length := by
      rw [Real.log_div hw.ne' hR.ne',Real.log_exp,Real.log_exp,abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith only [h₂]
    obtain ⟨c,hc,hstrength,hsize⟩ := starting_size ho hn
    have hstat : Point.Stationary (supply P) (Boot.first b) := (Boot.first_covariant (v := b) hc hmv).stationary
    have hsep' : ‖v-u‖ / Real.exp x ≤ K*(1+|Real.log z|) := by
      rw [dist_comm,dist_eq_norm] at hsep
      exact hsep
    obtain ⟨cell⟩ := hh ho.origin hn hw h₃ (exp_le a hx) (peeling x) rfl
      (V := Boot.first b) (Boot.first_measurable hc hmv)
      (by intro t htime; exact hp (v := b) hc hn hπ hε hstrength hsize 8 htime) (by
        intro _
        refine ⟨0,ho.steps,((Scan.full b).time 0).ge,?_⟩
        intro t htime ht'
        subst t
        exact ht (v := b) ho.origin hN) hz' hu (v-u) hsep'
    refine h' hz he hu (div_pos hw hR) ((div_le_one hR).mpr h₃) h₄
      (E := changed φ (Seed.copy W 0) B a.i) ?_ ?_ (hstat.tail (peeling x)
        (Real.exp x) u v (z/8)) cell
    · have hstart := ho.origin.start
      exact hstart.price.trans (Real.exp_le_exp.mpr (by
        linarith only [hstart.high,a.i.length_pos]))
    intro ω hω
    exact (Boot.centered_eval (v := b) hc (peeling x) (Real.exp x) u v ω hω).symm

end PointCut
end Critical.Shield.Method
