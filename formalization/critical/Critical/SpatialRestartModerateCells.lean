import Critical.SpatialRestartModerateScale
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance moderateCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

def moderateFloor (M : ℝ) := M^(-3/4:ℝ)

theorem moderate_arc (P : ProbabilityMeasure Ω) (m : Method q.setup)
    {C f d : ℝ} (hc : 0 < C) (hf : 0 < f) (hd : 0 < d) (k r : ℕ) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, z = roughThreshold f N 4 → z ≤ 1 →
      ∀ {i}, i ∈ Finset.Ico s.first (j+1) →
      ∀ {X : Space Ω → ℝ}, CellsAt (supply P) N (ratioAt a j x i) z C k r X →
      (supply P).real {ω | moderateFloor N/16*fraction j i < |X ω|} ≤ 4*Real.exp (-(2*d*N*z^2)) := by
  have hj' : 0 < 2*d := by positivity
  have h := small_scale (A := countFactor q * 2)
    (Colored.coeff_pos hc hj').le hf k r
  filter_upwards [h,cells_tail (μ := supply P) hc hj' hf,eventually_ge_atTop (1:ℝ)]
    with N hn hb hN
  intro a ha j hj x hx s z hz hu i hi X H
  subst N
  subst z
  let z := roughThreshold f a.i.length 4
  have hz : roughThreshold f a.i.length 4 ≤ z := le_rfl
  obtain ⟨hp,hq,hl,hr⟩ := s.ratioAt_bounds hN hj hx hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2
  have hh : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hi')
  have hg := countFactor_pos q
  have hw := hn hp hq hl (by positivity : 0 ≤ (j:ℝ)-i+2)
    (hr.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (Real.log z)))
      (by positivity : 0 ≤ countFactor q*2)))
  refine (measureReal_mono ?_).trans (hb hz hu hp hl H)
  intro ω hω
  change moderateFloor a.i.length/16*fraction j i < |X ω| at hω
  refine lt_of_le_of_lt ?_ hω
  rw [fraction_eq hi',← mul_div_assoc, mul_one]
  have hz' : 0 < moderateFloor a.i.length := by have := a.i.length_pos;unfold moderateFloor;positivity
  have hc' : (j:ℝ)-i+1 ≤ (j:ℝ)-i+2 := by linarith
  refine le_trans ((le_div_iff₀ (by positivity)).mpr hw) ?_
  rw [sq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hc' (by positivity))

theorem moderate_first_payment {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {C f d : ℝ} (hc : 0 < C) (hf : 0 < f) (hd : 0 < d) (k r : ℕ) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {z b : ℝ}, z = roughThreshold f N 4 → z ≤ η → z ≤ 1 →
      0 < b → b ≤ 1 → |Real.log b| ≤ 20*Real.log N →
      ∀ {X Y : Z → ℝ} {E : Set Z}, μ.real E ≤ Real.exp (-N) →
      (∀ ω ∉ E, X ω = Y ω) → ∀ {T : Z → ℝ},
      μ.real {ω | moderateFloor N/8 < |Y ω|} = μ.real {ω | moderateFloor N/8 < |T ω|} →
      CellsAt μ N b z C k r T → μ.real {ω | moderateFloor N/8 < |X ω|} ≤
        4*Real.exp (-(2*d*N*z^2)) := by
  have hj : 0 < 2*d := by positivity
  have hj' : 0 < 2*(2*d) := by positivity
  have h := small_scale (A := 1) (Colored.coeff_pos hc hj').le hf k r
  refine ⟨1/(2*(2*d)),by positivity,?_⟩
  filter_upwards [h,cells_tail (μ := μ) hc hj' hf,eventually_ge_atTop (1:ℝ),
    absorb (C := 5) hj hf] with N hn hb hN ha
  intro z b hz hs hu hp hq hl X Y E hE he T ht H
  have hw := hn hp hq hl zero_le_one
    (by simpa only [one_mul] using logMass_large b (roughThreshold f N 4) : (1:ℝ) ≤ 1*logMass b (roughThreshold f N 4))
  rw [one_pow,mul_one] at hw
  have hz' := (threshold hf hN).le.trans_eq hz.symm
  have hz'' : 0 < moderateFloor N := by have := zero_lt_one.trans_le hN; unfold moderateFloor; positivity
  rw [← hz] at hw
  have h₀ : μ.real {ω | moderateFloor N/8 < |Y ω|} ≤ 4*Real.exp (-(2*(2*d)*N*z^2)) := by
    rw [ht]
    refine (measureReal_mono ?_).trans (hb hz.ge hu hp hl H)
    intro ω hω
    exact lt_of_le_of_lt (hw.trans (by linarith only [hz''] : moderateFloor N/16 ≤ moderateFloor N/8)) hω
  have h₁ : μ.real E ≤ Real.exp (-(2*(2*d)*N*z^2)) := by
    have hh := (le_div_iff₀ hj').mp hs
    have hh' : z^2*(2*(2*d)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show z^2 ≤ z by nlinarith only [mul_le_mul_of_nonneg_left hu hz']) hj'.le).trans hh
    refine hE.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hh' (zero_le_one.trans hN)]
  have hsub : {ω | moderateFloor N/8 < |X ω|} ⊆ {ω | moderateFloor N/8 < |Y ω|} ∪ E := by
    intro ω hω
    exact or_iff_not_imp_right.mpr fun hω' => by
      change moderateFloor N/8 < |Y ω|
      rw [← he ω hω']
      exact hω
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₀ h₁).trans ?_))
  have hl' : 5 ≤ 5*(1+Real.log N) := by linarith only [Real.log_nonneg hN]
  have H := (mul_le_mul_of_nonneg_right hl' (Real.exp_nonneg _)).trans (ha hz.ge)
  linarith only [H,Real.exp_pos (-(2*d*N*z^2))]

theorem moderate_initial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (J : ℝ)
    (hl : 0 ≤ L+1) (hb : 0 < B) (hm : m.Profiles) (hmv : MovingProbes m)
    {d f K : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ {j}, ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, z = roughThreshold f N 4 → z ≤ η → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      (supply P).real {ω | moderateFloor N/8 < |s.initialDiff u v W φ ω|} ≤ 4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨A,hA,hp⟩ := Boot.initial_price_point W φ m (L+1) B hmv
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨H,γ,N₀,hH,hγ,ht⟩ := Boot.first_tape W φ m (L+1) B hm
  obtain ⟨C,hC,hh⟩ := at_origin W φ m hl hb hH hγ hA hK 8
  obtain ⟨η,hη,h⟩ := moderate_first_payment (μ := supply P) (zero_lt_one.trans_le hC) hf hd 8 16
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_ge_atTop N₀,
    eventually_ge_atTop (2*Real.pi),eventually_ge_atTop (2*(φ.radius+3))] with N h' hn hN hπ hε
  intro a ha ho j x hx s z hz he hu u v hsep
  subst N
  have hz' := (threshold hf hn).trans_le hz.ge
  have hw' : 0 < moderateFloor a.i.length := by have := a.i.length_pos;unfold moderateFloor;positivity
  cases s with
  | mesh i hi hlo hup =>
    simp only [mesh_initial,abs_zero,not_lt.mpr (by positivity : 0 ≤ moderateFloor a.i.length/8),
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
        (Real.exp x) u v (moderateFloor a.i.length/8)) cell
    · have hstart := ho.origin.start
      exact hstart.price.trans (Real.exp_le_exp.mpr (by
        linarith only [hstart.high,a.i.length_pos]))
    intro ω hω
    exact (Boot.centered_eval (v := b) hc (peeling x) (Real.exp x) u v ω hω).symm

end PointCut
end Critical.Shield.Method
