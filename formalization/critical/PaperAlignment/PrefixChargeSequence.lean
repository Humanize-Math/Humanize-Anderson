import PaperAlignment.PrefixChargeEarly
import Critical.ClockTimeFace

/-! Remove the arbitrary early/late split and evaluate the denominator
at the observed log radius itself on each closed arc. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeSequenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {i j : ℕ} {u x y g A D : ℝ}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

variable {M : ℝ}

def prefixCoordinate (a : Course (Space Ω) m) (t : ℝ) :=
  1 + a.x - (t-a.r.logPoint 0)/a.i.length

theorem prefix_coordinate_limit (hl : Tendsto (length v) atTop atTop)
    (hM : Tendsto (margin v) atTop (𝓝 M)) {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ (v n).p.r.arc (v n).j) :
    Tendsto (fun n => prefixCoordinate (v n).p (t n)) atTop (𝓝 M) := by
  refine hM.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hl))
  let b := v n
  have hn := b.p.i.length_pos
  have hu := b.p.r.log_rise_le b.inside
  have h₀ : t n ∈ b.p.r.arc b.j := ht n
  rw [dist_comm,Real.dist_eq,Alarm.margin,prefix_margin_eq]
  have he : prefixCoordinate b.p (t n) -
      (1+b.p.x - (b.p.r.logPoint (b.j+1)-b.p.r.logPoint 0)/b.p.i.length) =
      (b.p.r.logPoint (b.j+1)-t n)/b.p.i.length := by unfold prefixCoordinate; ring
  rw [he,abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₀.2) hn.le)]
  exact div_le_div_of_nonneg_right (by linarith only [hu,h₀.1]) hn.le

theorem PeelControl.prefix_variance_limit (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CapPrefix W φ L B J rates (v n))
    (hM : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M) {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ (v n).p.r.arc (v n).j)
    (hc : ∀ n, closeCap (v n) rates φ J (t n)) :
    Tendsto (fun n => length v n * prefixVariance P (v n).p (v n).j (t n))
      atTop (𝓝 (Alarm.variance M)) := by
  rw [tendsto_def]
  intro s hs
  by_contra hf
  obtain ⟨σ,hσ,hout⟩ := extraction_of_frequently_atTop (not_eventually.mp
    (show ¬ ∀ᶠ n in atTop, length v n * prefixVariance P (v n).p (v n).j (t n) ∈ s from hf))
  have aux (ρ : ℕ → ℕ) (hr : StrictMono ρ)
      (hd : (∀ n, EarlyDecision (v (σ (ρ n)))) ∨ (∀ n, ¬ EarlyDecision (v (σ (ρ n))))) :
      False := by
    let τ := σ ∘ ρ
    let w := v ∘ τ
    have hu' := (hσ.comp hr).tendsto_atTop
    have hw : Tendsto (length w) atTop atTop := hl.comp hu'
    have hwm : Tendsto (margin w) atTop (𝓝 M) := hM.comp hu'
    have ha' (n) : CapPrefix W φ L B J rates (w n) := ha (τ n)
    have hq : Tendsto (fun n => length w n * prefixVariance P (w n).p (w n).j (t (τ n)))
        atTop (𝓝 (Alarm.variance M)) := by
      rcases hd with hd|hd
      · exact h.early_variance_limit hu hm hb hw ha' hwm hp hd
          (fun n => ht (τ n)) (fun n => hc (τ n))
      have hh (n : ℕ) : Nonempty (w n).Retained := by
        obtain ⟨r,_⟩ := (cut_dichotomy (b:=w n) (ha' n).record.origin.regular).resolve_left (hd n)
        exact ⟨r⟩
      exact h.arc_variance_limit hu hm hmv hb hw ha' hwm hp (fun n => Classical.choice (hh n))
        (fun n => ht (τ n)) (fun n => hc (τ n))
    obtain ⟨n,hn⟩ := (hq.eventually (eventually_mem_set.mpr hs)).exists
    exact hout _ hn
  by_cases he : ∃ᶠ n in atTop, EarlyDecision (v (σ n))
  · obtain ⟨ρ,hr,hd⟩ := extraction_of_frequently_atTop he
    exact aux ρ hr (.inl hd)
  obtain ⟨ρ,hr,hd⟩ := extraction_of_frequently_atTop (not_frequently.mp he).frequently
  exact aux ρ hr (.inr hd)

end Critical.Shield.Method
