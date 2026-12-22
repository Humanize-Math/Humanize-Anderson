import Critical.TransitHeatTilePanel
import Critical.TransitHeatRarePower
import Critical.TransitHeatRareEnd

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTilePointsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def TileRead (f n : ℕ) : Prop :=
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
      p.Points h v (U j₀) (Real.exp (A/32) * (‖kinetic v.2.1‖+D+Real.exp (-2*A)))

theorem tile_points {bad : Set (ℕ → Ω)} {j n f : ℕ}
    (hj : j₀ = j+1) (hy : y ∈ s.grid.arc (j+1))
    (ha : s.Account (Real.exp (2*A))) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : -A/100 ≤ y) (hb : y ≤ 0) (hF : RareFields W φ (Real.exp (2*A)))
    (hk : 0 ≤ K) (hp : PulseWeight 1 K) (hc : K^2*Real.exp (-70*A) ≤ Real.exp (-2*A))
    (hA : 1+Real.exp (A/64) ≤ Real.exp (A/32))
    (hm : MeasurableSet bad) (hr : (ν₀).real bad ≤ Real.exp (-scatterPrice m*A))
    (ht : h.TilePanel (p.inside hj) hy bad f n) : p.TileRead h f n := by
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
  have hs : (a₀).S ≤ 1 := by rw [p.contact_exp h,Real.exp_le_one_iff]; linarith
  let Z := ‖kinetic v.2.1‖+D+Real.exp (-2*A)
  have hz : Real.exp (-2*A) ≤ Z := le_add_of_nonneg_left (by positivity)
  have hz' : 0 ≤ Z := (Real.exp_pos _).le.trans hz
  have hc' : K^2*Real.exp (-70*A)+tilePrice v A D ≤ Real.exp (A/32)*Z := by
    have hh := add_le_add (hc.trans hz) (le_refl (Real.exp (A/64)*Z))
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right hA hz'])
  have ht' : 0 ≤ tilePrice v A D := mul_nonneg (Real.exp_pos _).le hz'
  have hu' := p.terminal_meas h hw v hM
  refine ⟨hM,.of_forall fun x => ?_⟩
  refine (split_power (a₀) hk hp hs (Real.exp_pos _).le ht' hm hu' hr₀ x ?_).increase
    (by positivity) hc'
  have hμ : (ν).restrict badᶜ ≤ (ν₀).restrict (h.safe (j+1)) := by
    rw [hj]
    exact Measure.restrict_le_self
  have ho : ∀ i, ∀ l ∈ Finset.Ico (pick i) (j+1), off (l+1) := by rwa [← hj]
  have hb' : ∀ᵐ z ∂(ν).restrict badᶜ, z ∉ bad := ae_restrict_mem hm.compl
  obtain ⟨G,hG,hg⟩ := he a X hX hv hU ho hd hD hμ hb' x
  refine ⟨G,hG,?_⟩
  filter_upwards [hg] with z hgz
  rw [terminal,shiftedJet,he',hj]
  exact hgz


end Gauge.Shot
end Critical.Shield.Method.Vary
