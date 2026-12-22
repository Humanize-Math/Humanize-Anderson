import Critical.JointCellJump
import Critical.JointCellBoot
import PaperAlignment.ShapeCellStart
import PaperAlignment.ShapeBoot
import PaperAlignment.ShapeCellOrigin
import PaperAlignment.ShapeCellPulse

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

local instance segCostSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Force


theorem segment_initial_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (J : ℝ)
    (hl : 0 ≤ L+1) (hb : 0 < B) (hm : m.Profiles) (hmv : MovingProbes m)
    {d f K : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ {j}, ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ η → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      (supply P).real {ω | z/8 < |s.initialDiff u v W (segment φ χ t₀ ht₀) ω|} ≤ 4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨A,hA,hp⟩ := Boot.segment_initial_price_point W φ m (L+1) B χ hmv
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨H,γ,N₀,hH,hγ,ht⟩ := Boot.segment_first_tape (L := L+1) (B := B) W φ χ m hm
  obtain ⟨C,hC,hh⟩ := segment_at_origin W φ χ m hl hb hH hγ hA hK 8
  obtain ⟨η,hη,h⟩ := first_payment (μ := supply P) (zero_lt_one.trans_le hC) hf hd 8 16
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_ge_atTop N₀,
    eventually_ge_atTop (2*Real.pi),eventually_ge_atTop (2*((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius+3))] with N h' hn hN hπ hε
  intro t₀ ht₀ a ha ho j x hx s z hz he hu u v hsep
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
    obtain ⟨cell⟩ := hh ht₀ ho.origin hn hw h₃ (exp_le a hx) (peeling x) rfl
      (V := Boot.first b) (Boot.first_measurable hc hmv)
      (by intro t htime; exact hp ht₀ (v := b) hc hn hπ hε hstrength hsize 8 htime) (by
        intro _
        refine ⟨0,ho.steps,((Scan.full b).time 0).ge,?_⟩
        intro t htime ht'
        subst t
        exact ht ht₀ (v := b) ho.origin hN) hz' hu (v-u) hsep'
    refine h' hz he hu (div_pos hw hR) ((div_le_one hR).mpr h₃) h₄
      (E := changed (segment φ χ t₀ ht₀) (Seed.copy W 0) B a.i) ?_ ?_ (hstat.tail (peeling x)
        (Real.exp x) u v (z/8)) cell
    · have hstart := ho.origin.start
      exact hstart.price.trans (Real.exp_le_exp.mpr (by
        linarith only [hstart.high,a.i.length_pos]))
    intro ω hω
    exact (Boot.centered_eval (v := b) hc (peeling x) (Real.exp x) u v ω hω).symm

theorem segment_jump_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (J : ℝ)
    (hl : 0 ≤ L+1) (hb : 0 < B) (hm : m.Profiles) (hmv : MovingProbes m)
    {d f K : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ {j}, j ≤ a.r.k → priorSafe a P j →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ η → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      ∀ i ∈ Finset.Ico s.first j,
      (supply P).real {ω | z/16*fraction j i < |jump P u v a x i ω|} ≤
        4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨A,hA,hp⟩ := segment_pulse_price W φ χ m (L+1) B hm
  obtain ⟨H,γ,hH,hγ,ht⟩ := segment_pulse_tape W φ χ m (L+1) B hm
  obtain ⟨C,hC,hh⟩ := segment_at_origin W φ χ m hl hb hH hγ hA hK 8
  obtain ⟨η,hη,h⟩ := charge_cell P m (zero_lt_one.trans_le hC) hf hd 8 16
  refine ⟨η,hη,?_⟩
  filter_upwards [hp,ht,h,eventually_ge_atTop (1:ℝ)] with N hp' ht' h' hn
  intro t₀ ht₀ a ha ho j hj hs x hx s z hz he hu u v hsep i hi
  subst N
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
  have hi' := hi₁.trans_le hj
  have hs' : priorSafe a P (i+1) := fun l hl => hs l (hl.trans_le hi₁)
  have hc := (ho.control_stationary hmv hi' (a.r.arc_left (i+1))).1
  have hd' := (ho.control_stationary hmv hi'.le (a.r.arc_right i)).1
  have hcov := (covariant ho hmv hi' (a.r.arc_left (i+1))).sub
    (covariant ho hmv hi'.le (a.r.arc_right i)).lift
  have hstat : Point.Stationary (supply P) (pulseField a i) := hcov.stationary
  have hjump : jump P u v a x i =
      Point.linear (supply P) (pulseField a i) (peeling x) (Real.exp x) u v :=
    linear_sub hc hd' (peeling x) (Real.exp x) u v
  rw [hjump,hstat.tail]
  have hi₂ : i ∈ Finset.Ico s.first (j+1) :=
    Finset.mem_Ico.mpr ⟨hi₀,hi₁.trans (Nat.lt_succ_self j)⟩
  refine h' rfl hj hx s hz he hu hi₂ (Classical.choice ?_)
  rw [ratioAt,right,if_neg hi₁.ne,Real.exp_sub]
  have hhx : Real.exp (a.r.logPoint (i+1)) ≤ Real.exp x :=
    Real.exp_le_exp.mpr ((a.r.logPoint_mono hi₁).trans hx.1)
  have hz' := (threshold hf hn).trans_le hz
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  obtain ⟨cell⟩ := hh ht₀ ho.origin hn (Real.exp_pos _) hhx (exp_le a hx) (peeling x) rfl
    (V := pulseField a i) (fun f => (hc.meas f).sub (hd'.meas f))
    (by intro t ht; exact hp' ht₀ ho.origin rfl i hi' hs' 8 ht) (by
      intro hsmall
      have hi₃ : i+1 < a.r.k := by
        by_contra! hle
        have hj' : j = a.r.k := le_antisymm hj (hle.trans hi₁)
        rw [hj',a.r.last_arc,Set.mem_singleton_iff] at hx
        rw [le_antisymm hi' hle,← hx] at hsmall
        linarith only [hsmall,Real.exp_pos x]
      refine ⟨i+1,hi₃,?_,ht' ht₀ ho.origin rfl i hi₃ hs'⟩
      rw [Mesh.logPoint,min_eq_left hi',Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),
        Real.sq_sqrt (a.r.pos _).le])
    hz' hu (v-u) (heq ▸ hsep)
  exact ⟨cell⟩

end PointCut
end Critical.Shield.Method
