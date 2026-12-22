import Critical.AlarmEarlier
import Critical.AlarmFocus

/-! Reduction to identifying the weak PDE and marked limits. The
operator compactness, the time ratios, the joint selection and the
correction pairings are all consequences of the finite mesh here. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e h : EuclideanRealL2} {J : ℝ}

abbrev windows (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω) (n : ℕ) :=
  (v n).site.window (z n)

abbrev LowIndex (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω) :=
  ∀ n, Ray (windows v z n) (4/3*(10*q.setup.δ))

abbrev HighIndex (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω) :=
  ∀ n, High (windows v z n) (m.H-3)

namespace Series
variable (x : Series v z)

def earlier_input (e : EuclideanRealL2) (d : ℕ) := rareEuclideanCorrection (x.positive d) e

def mark (e : EuclideanRealL2) (d : ℕ) :=
  ⟪x.earlier_input e d,x.S (d+1) (x.earlier_input e d)⟫_ℝ

/-- Identification is required on a single direction at each relative
time. For the square only the upper bound as the relative time
vanishes is needed. -/
structure Known (h e : EuclideanRealL2) (J : ℝ) : Prop where
  now : Nonempty (Solution h (x.R 0 ((1/100:ℝ) • e)) ((1/100:ℝ) • e) zero_lt_one)
  back : Tendsto (fun n => (v n).j) atTop atTop → ∀ η : ℝ, 0 < η →
    ∃ᶠ d in atTop, Nonempty (Solution h (x.R (d+1) (x.earlier_input e d))
      (x.earlier_input e d) (x.positive d)) ∧ x.mark e d < J*‖e‖^2+η

theorem earlier {p : LowIndex v z} (a : Rays p e)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) {η : ℝ} (d : ℕ) (hs : x.scale d < η)
    (he : Solution h (x.R (d+1) (x.earlier_input e d))
      (x.earlier_input e d) (x.positive d)) (hh : x.mark e d < J*‖e‖^2+η) :
    Nonempty (EarlierTest h e (δ := 10*q.setup.δ) p η J) := by
  let f := x.earlier_input e d
  have ht := x.ratio hj d
  have hb : ∀ᶠ n in atTop,
      ‖((x.track n).past d).stage.response (v n).time ((windows v z n).view.adjoint f)‖^2 <
        J*‖e‖^2+η :=
    ((x.limits (d+1)).marked f).eventually (gt_mem_nhds hh)
  exact ⟨⟨x.scale d,x.positive d,fun n => (x.track n).past d,
    ht.eventually (ge_mem_nhds hs),fun n => (windows v z n).view.adjoint f,
    x.R (d+1) f,he,a.pair f,a.kernel (fun n => ((x.track n).past d).stage.pos)
      (x.positive d) ht,(x.limits (d+1)).pair f,(hb.mono fun _ h => h.le).frequently⟩⟩

theorem repair {p : LowIndex v z} (a : Rays p e) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hk : x.Known h e J) : Nonempty (Repair h (δ := 10*q.setup.δ) p J) := by
  let f := (1/100:ℝ) • e
  refine ⟨⟨e,x.R 0 f,fun n => (x.track n).now,fun n => (windows v z n).view.adjoint f,
    Classical.choice hk.now,a.pair f,(x.limits 0).pair f,?_⟩⟩
  by_cases hj : Tendsto (fun n => (v n).j) atTop atTop
  · right
    intro η hη
    obtain ⟨d,⟨⟨he⟩,hh⟩,hs⟩ :=
      ((hk.back hj η hη).and_eventually (x.small.eventually (gt_mem_nhds hη))).exists
    exact ⟨id,strictMono_id,x.earlier a hj d hs he hh⟩
  · left
    rw [tendsto_atTop] at hj
    push_neg at hj
    obtain ⟨k,hk⟩ := hj
    obtain ⟨ρ,hρ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp hk)
    exact bounded_ray_unit (v := v ∘ ρ) (ω := z ∘ ρ) (a.sub hρ)
      (fun n => hr (ρ n)) k (.of_forall fun n => le_of_not_ge (hh n))

theorem probe {p : HighIndex v z} {f : EuclideanRealL2}
    (hr : ∀ n, unitTorusL2Conjugation
      ((windows v z n).probes.p (p n).i (p n).y) = (windows v z n).probes.p (p n).i (p n).y)
    (hl : Tendsto (fun n => (windows v z n).view
      ((windows v z n).probes.p (p n).i (p n).y)) atTop (𝓝 f))
    (hf : ‖f‖ ≤ 1) (he : Solution h (x.R 0 f) f zero_lt_one) :
    Nonempty (ProbeEquation h p (10*q.setup.δ)) :=
  ⟨⟨fun n => (x.track n).now,f,x.R 0 f,hf,he,
    (x.limits 0).moving (mul_pos (by norm_num) q.setup.pos) hr hl⟩⟩

end Series

def Matrices (v : ℕ → Visit (law P : Measure (Space Ω)) scope) :=
  ∃ (G : ℕ → KineticMatrix) (hg : ∀ n, matrixCube (G n) (1/8)),
    Tendsto G atTop (𝓝 1) ∧ ∀ n, (v n).p.a = matrixHeat (G n) (hg n)

theorem Matrices.sub (a : Matrices v) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    Matrices (v ∘ ρ) := by
  obtain ⟨G,hg,hG,ha⟩ := a
  exact ⟨G ∘ ρ,fun n => hg (ρ n),hG.comp hρ.tendsto_atTop,fun n => ha (ρ n)⟩

theorem joint_low (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (a : Matrices v) (p : LowIndex v z)
    (hu : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧
      Rays (b := windows (v ∘ ρ) (z ∘ ρ)) (fun n => p (ρ n)) e ∧
      Nonempty (Series (v ∘ ρ) (z ∘ ρ)) := by
  obtain ⟨G,hg,hG,ha⟩ := a
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    have hh := Visit.period hl (fun n => (hr n).high)
    simp only [one_div] at hh
    exact hh
  obtain ⟨t,e,ht,he⟩ := extract_rays (p := p) (B := m.width.B) hp
    (fun n => le_rfl) hg hG ha hu
  obtain ⟨ρ,hρ,h⟩ := select_series (b := v ∘ t) (fun n => hr (t n)) (z ∘ t)
  exact ⟨t ∘ ρ,e,ht.comp hρ,he.sub hρ,h⟩

end Critical.Shield.Alarm

