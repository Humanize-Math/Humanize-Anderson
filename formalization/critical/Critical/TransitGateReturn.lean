import Critical.RollingSwitch
import Critical.StripInward
import Critical.StripFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateReturnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {x : State} {j : ℕ} {S : ℝ} {g : Gauge W φ m B A} {v : Gauge W φ m B M}
open Reset (PrefixCap IncomingFacts)


/- A pre-insertion cap controls every face at the same time.  The
induction uses the tie to the original face, not pairwise accumulation. -/
theorem gate_faces (h : Inward a P R S) (hj : Face a t j)
    (he : Earlier a P (19/20*R) j) (hc : Current a P (19/20*R) j t) :
    Through a P t R := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro z hz hzt
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact (he _ hl _ hz).trans (mul_le_mul_of_nonneg_right
        (by linarith only [h.large]) a.i.variance_pos.le)
    · exact (hc _ ⟨hz.1,hzt⟩).trans (mul_le_mul_of_nonneg_right
        (by linarith only [h.large]) a.i.variance_pos.le)
    have hti := hj.inside.2.trans ((a.r.logPoint_mono hl).trans hz.1)
    obtain rfl := le_antisymm hzt hti
    have hp : withinCap a P (S*a.i.variance) i := by
      intro k hk u hu
      exact (ih k hk (hk.le.trans hi) u hu
        (hu.2.trans ((a.r.logPoint_mono hk).trans hz.1))).trans_lt
        (mul_lt_mul_of_pos_right (by linarith only [h.gap,h.large]) a.i.variance_pos)
    have hh := h.reliable.1 i hi (h.reliable.2 i hi hp) j hl.le _ hj.inside hz
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans hh,hc _ (right_mem_Icc.mpr hj.inside.1),
      mul_le_mul_of_nonneg_right h.large a.i.variance_pos.le,a.i.variance_pos]

/-- A bound conditional on the larger cap implies continuation to the
entire interval, starting from an arbitrary early subinterval. -/
theorem gate_extension (h : Inward a P R S) (hr : 80 ≤ R)
    (hc : ∀ i ≤ a.r.k, ContinuousOn (heightAt a P i) (a.r.arc i))
    (h₀ : a.r.logPoint 0 ≤ c) (he : Margin a P c R)
    (hm : ∀ t ∈ Ioc c y, Through a P t R → ∀ i, Face a t i →
      |heightAt a P i t| ≤ (9*R/2+1)*a.i.variance) :
    Through a P y R := by
  have hp := a.i.variance_pos
  have hs : ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, t ≤ y →
      Earlier a P (19/20*R) j → Current a P (19/20*R) j t →
      |heightAt a P j t| ≤ 5*(19/20*(19/20*R))*a.i.variance := by
    intro j hj t ht hy h₁ h₂
    rcases le_or_gt t c with hl|hl
    · exact (he j hj t ht hl).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hr]) hp.le)
    exact (hm t ⟨hl,hy⟩ (gate_faces h ⟨hj,ht⟩ h₁ h₂) j ⟨hj,ht⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hr]) hp.le)
  have hext : ExtendGrid a P y (19/20*R) := by
    refine ⟨hc,?_,hs⟩
    intro i hi ht he'
    cases i with
    | zero =>
      exact (he _ hi _ (a.r.arc_left _) h₀).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hr]) hp.le)
    | succ i =>
      have hw : withinCap a P (S*a.i.variance) (i+1) :=
        fun k hk z hz => (he' k hk z hz).trans_lt
          (mul_lt_mul_of_pos_right (by linarith only [h.gap,hr]) hp)
      have hh := h.reliable.1 _ hi (h.reliable.2 _ hi hw) i (Nat.le_succ _) _
        (a.r.arc_right i) (a.r.arc_left _)
      have hb := hs i (Nat.le_of_succ_le hi) _ (a.r.arc_right i) ht
        (fun k hk => he' k (Nat.lt_succ_of_lt hk)) (he' i (Nat.lt_succ_self _))
      linarith only [(abs_sub_abs_le_abs_sub _ _).trans hh,hb,
        mul_le_mul_of_nonneg_right hr hp.le,hp]
  exact fun j hj t ht hy => (hext.through (by linarith only [hr]) j hj t ht hy).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) hp.le)

theorem switch_return (h : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -β*M) (hr : 80 ≤ R) (hw : Inward (v.sample x) P R S)
    (hv : Margin (v.sample x) P (g.grid.logPoint 0) R)
    (hg : Margin (g.rolling M x) P y R) :
    Through (v.sample x) P y R := by
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  apply gate_extension hw hr (visible (v.valid hx)) (g.start_order v hl) hv
  intro t ht hv' j hj
  have hh : t ≤ g.grid.logPoint g.grid.k :=
    (ht.2.trans (hy.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le)))).trans_eq
      (final_radius (g.rolling M x)).symm
  obtain ⟨i,hi⟩ := g.grid.first_spec ht.1.le hh
  have hf : Face (g.rolling M x) t (g.grid.firstFace t) := ⟨i,hi⟩
  have hp : PrefixCap (g.rolling M x) P (g.grid.firstFace t) t R := by
    intro l hl z hz hzt
    exact (hg l (hl.trans i) z hz (hzt.trans ht.2)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hr]) (g.rolling M x).i.variance_pos.le)
  have hcmp := h.compare hn he g v x hx (ht.2.trans hy) hf hj hv' (.inl hp)
  have hb := hg _ hf.bound t hf.inside ht.2
  rw [g.same_input v hl] at hb
  rw [abs_sub_comm] at hcmp
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans hcmp,hb]

end Critical.Shield.Method.Vary

