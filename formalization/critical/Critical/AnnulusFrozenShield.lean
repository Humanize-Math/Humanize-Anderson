import Critical.AnnulusBallCrop
import Critical.AnnulusFrozenPast


noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annulusFrozenShieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}



private theorem localized_lift {N τ : ℝ} (i : Cutoff) (b : Mesh q.setup N τ)
    {l j : ℕ} (hj : l ≤ j) {U : Set UnitTorus}
    (h : m.localized W φ i b l U A) :
    m.localized W φ i b j U A := by
  obtain ⟨S,hs,rfl,hl⟩ := h
  let view (u : Tape j) : Tape l := fun z => u (Fin.castLE (Nat.add_le_add_right hj 2) z)
  have hm : Measurable view := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact ⟨view ⁻¹' S,hs.preimage hm,rfl,fun _ _ he => hl _ _ (fun t => he _)⟩

private theorem padding_mono {N τ : ℝ} (i : Cutoff) (b : Mesh q.setup N τ)
    {l j : ℕ} (hl : l ≤ j) (hj : j < b.k) :
    m.padding φ i b l ≤ m.padding φ i b j := by
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (b.increasing (Nat.succ_le_succ hl) hj)) m.d.φ.radius_nonneg)

theorem Shrink.shield (hκ : 0 < κ) (hs : Shrink W φ v A (κ/2)) :
    Shielded W φ v A κ := by
  obtain ⟨l,hl,y,R,hR,he,ha⟩ := hs
  have hh : 0 ≤ m.padding φ v.p.i v.p.r l :=
    le_max_of_le_left (mul_nonneg v.p.i.positive.le φ.radius_nonneg)
  have h₀ := mul_pos hκ v.radius_pos
  have hb : m.padding φ v.p.i v.p.r 0 ≤ κ*v.radius :=
    (padding_mono _ _ (Nat.zero_le l) (hl.trans v.inside)).trans (by linarith only [he,h₀,hR])
  refine ⟨y,hκ,hb,?_⟩
  intro k hk u hu hp E hE
  have hj : max k l < v.p.r.k := max_lt (hk.trans_lt v.inside) (hl.trans v.inside)
  have hw : m.padding φ v.p.i v.p.r (max k l) ≤ u := by
    rcases le_total l k with h|h
    · rwa [max_eq_left h]
    rw [max_eq_right h]
    linarith only [he,hR,hu,h₀]
  refine m.localized_indep W φ v.p.i v.p.r hj Metric.isClosed_closedBall.isCompact
    Metric.isOpen_ball.isClosed_compl.isCompact
    (U := Metric.closedBall y (R+u)) (V := (Metric.closedBall y (R+u))ᶜ)
    ?_ ?_ disjoint_compl_right
    (localized_lift _ _ (le_max_right k l) ha) (localized_lift _ _ (le_max_left k l) hE)
  · intro x hx z hz
    exact Metric.mem_closedBall.mpr <| (dist_triangle z x y).trans
      ((add_le_add ((Metric.mem_closedBall.mp hz).trans hw)
        (Metric.mem_closedBall.mp hx)).trans_eq (add_comm _ _))
  · intro x hx z hz hz'
    apply hx
    apply Metric.mem_ball.mpr
    have h₁ := (dist_comm x z).trans_le ((Metric.mem_closedBall.mp hz).trans hw)
    have h₂ := Metric.mem_closedBall.mp hz'
    linarith only [dist_triangle x z y,h₁,h₂,hu,hh,he,h₀]

end Critical.Shield.Alarm.OffBall
