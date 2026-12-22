import Critical.TransitHeatFarL1
import Critical.TransitHeatTilePoints

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarPointsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))

open Backheat Room
open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)

/-- Finite deterministic restart list for a terminal heated test. -/
def StripRead (f n : ℕ) : Prop :=
  ∃ pick : Fin (2*n+1) → ℕ,
    ∃ hp : ∀ i, pick i+1 < j₀,
    (∀ i, A^f*s.grid.t (pick i+1) ≤ s.grid.t j₀ ∧
        s.grid.t j₀ ≤ A^(f+2+2*(4*n))*s.grid.t (pick i+1)) ∧
    ∀ (a : ℝ) (X : Tangent.Match.Velocity MatrixData), X.1 = 1 →
      let v := direction (reverseVelocity a w.2.1.2.1 X)
      ‖v‖ ≤ Real.exp (8*A) → ∀ {U off}, WindowResponse h U off →
      (∀ i, ∀ l ∈ Finset.Ico (pick i) j₀, off (l+1)) →
      AEStronglyMeasurable (U j₀) ν →
      Integrable (fun z => ‖U j₀ z‖^4) ν₀ →
      (∫ z, ‖U j₀ z‖^4 ∂ν₀) ≤ Real.exp (2*crudePrice m*A) →
      ∀ {D : ℝ}, 0 ≤ D →
      (∀ i, (s.full_trial ((hp i).trans_le p.bound)).blockNorm h a X
        (U (pick i)) ≤ ENNReal.ofReal D) →
      Local (a₀) ν (p.terminal h v (p.shiftedJet h v (U j₀))) (Rate v A D y)

theorem strip_points {bad : Set (ℕ → Ω)} {j n f : ℕ}
    (hj : j₀ = j+1) (hy : y ∈ s.grid.arc (j+1))
    (ha : s.Account (Real.exp (2*A))) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : -A/100 ≤ y) (hb : y ≤ 0) (hF : RareFields W φ (Real.exp (2*A)))
    (hk : 0 ≤ K) (hp : PulseWeight 1 K) (hc : K^2*Real.exp (-70*A) ≤ Real.exp (-2*A))
    (hA : 1+2*Real.exp (A/64) ≤ Real.exp (A/32))
    (hm : MeasurableSet bad) (hr : (ν₀).real bad ≤ Real.exp (-scatterPrice m*A))
    (ht : h.LocalPanel (p.inside hj) hy bad f n (Real.exp ((9/4)*y)))
    (hs : nearLoss (2*n+1) ((f+2+2*(4*n)+1+2)*(6*n+15)) A * Real.exp ((9/4)*y)^(15/16:ℝ) *
        (4*(3*A^2*Real.sqrt (Real.exp (2*y))))^4 / Real.exp (2*y)^3 ≤ Real.exp (y/16)) :
    p.StripRead h f n := by
  obtain ⟨pick,hu,ht,he⟩ := ht
  have hpick (i) : pick i+1 < j₀ := hj.symm ▸ Nat.succ_lt_succ (hu i)
  refine ⟨pick,hpick,fun i => by rw [hj]; exact ht i,?_⟩
  intro a X hX v hv U off hU hO hM hI h₄ D hd hD
  have hi : (ν₀).restrict bad ≤ ν₀ := Measure.restrict_le_self
  have hr' : ((ν₀).restrict bad).real univ ≤ Real.exp (-scatterPrice m*A) := by
    rwa [Measure.real_def,Measure.restrict_apply_univ]
  have hr₀ := p.terminal_rare h ha hw hx hb hv hF hi hr' hM (hU.size _ p.bound).1 hI h₄
  rw [Measure.restrict_restrict (h.safe_meas p.bound),Set.inter_comm,← Measure.restrict_restrict hm] at hr₀
  have he' : h.contact p.bound p.arc = h.contact (p.inside hj).le hy := by
    have hh : ∀ {l} (hl : l ≤ s.grid.k) (ha : y ∈ s.grid.arc l), l = j+1 →
        h.contact hl ha = h.contact (p.inside hj).le hy := by
      intro l hl hy' hl'
      subst l
      rfl
    exact hh _ _ hj
  have hu' := p.terminal_meas h hw v hM
  have hm' : (ν).real univ ≤ 1 := by
    refine (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans ?_
    simp
  have ha₀ := s.pos
  refine local_bound (a₀) hm' hk hp ha₀ (p.contact_exp h) hb hd
    (by unfold nearLoss; positivity) hc hA hs hm hu' hr₀ v ?_
  intro x
  have hμ : (ν).restrict badᶜ ≤ (ν₀).restrict (h.safe (j+1)) := by
    rw [hj]
    exact Measure.restrict_le_self
  have ho : ∀ i, ∀ l ∈ Finset.Ico (pick i) (j+1), off (l+1) := by rwa [← hj]
  have hb' : ∀ᵐ z ∂(ν).restrict badᶜ, z ∉ bad := ae_restrict_mem hm.compl
  have he'' := he a X hX hv hU ho hd hD hμ hb' x
  simp only [terminal,shiftedJet,he']
  rw [hj] at he'' ⊢
  exact he''

end Gauge.Shot
end Critical.Shield.Method.Vary
