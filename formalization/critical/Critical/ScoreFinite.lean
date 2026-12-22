import Critical.ScoreRow
import Critical.ScoreSampling

/-! Compactness converts estimates at fixed earlier times into one finite
list of probes. The observation rule and the cutoff length may both vary. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}


namespace Row

structure Geometry (a : Row W φ q L B) (D : ℝ) : Prop where
  cube : ∀ z, (a.spot z).CloseMatrix
  size : a.m.width.B ≤ D
  width : ∀ z, (a.spot z).w.width ≤ (a.spot z).w.radius

def Reliable (S : Row W φ q L B → Prop) (H T : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ a, S a → N ≤ a.len →
    (law P : Measure (Space Ω)).real (a.failures H) ≤ Real.exp (-(T*a.len))

variable {H J T D : ℝ}

theorem finite {ι : Type*} (hb : 0 ≤ D) (d : Direct.List) (S : ℕ → ι → Row W φ q L B → Prop)
    (hJ : 1 ≤ J) (hH : 0 ≤ H) (hδ : J*(8*(10*q.setup.δ)*(2*H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (E : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0))
    (hr : ∀ (n : ℕ) (u : ι), ∀ᶠ N in atTop, ∀ a, S n u a → N ≤ a.len →
      a.Geometry D ∧ a.m.probes = (bank hb d n).tests ∧
      a.Paid ha J T l E n (1/((n:ℝ)+1))) :
    ∀ᶠ n in atTop, ∀ u, Reliable (S n u) H T := by
  by_contra hf
  have hfail : ∃ᶠ n in atTop, ¬ (∀ u, Reliable (S n u) H T) := not_eventually.mp hf
  obtain ⟨r,hr₀,hbad⟩ := extraction_of_frequently_atTop hfail
  have hx (n : ℕ) : ∃ a : Row W φ q L B, (n:ℝ) ≤ a.len ∧ a.Geometry D ∧
      a.m.probes = (bank hb d (r n)).tests ∧ ∃ c ∈ Icc (0:ℝ) J, ∃ z ∈ a.failures H,
      ∀ i ≤ r n, ∀ j ≤ r n, j+1 ≤ a.v.j →
        a.excess ha c (l.probe i) j z ≤ E i j + 1/((r n:ℝ)+1) := by
    obtain ⟨u,hb⟩ := not_forall.mp (hbad n)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hr (r n) u)
    let U := max M (max (n:ℝ) (((r n:ℝ)+1)^2))
    unfold Reliable at hb
    have hc : ¬ (∀ a, S (r n) u a → U ≤ a.len →
        (law P : Measure (Space Ω)).real (a.failures H) ≤ Real.exp (-(T*a.len))) := by
      intro h
      apply hb
      filter_upwards [eventually_ge_atTop U] with N hN a hs hn
      exact h a hs (hN.trans hn)
    push_neg at hc
    obtain ⟨a,hs,hn,h⟩ := hc
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
    obtain ⟨hg,hp,he⟩ := hM a.len h₁ a hs le_rfl
    exact ⟨a,h₃,hg,hp,a.choose he h₄ h⟩
  choose a hl hg hp c hc z hz he using hx
  let A (n : ℕ) := (a n).spot (z n)
  refine Spot.escape (a := A) (d := d) (hb := hb) hJ hH hδ
    (tendsto_atTop_mono hl tendsto_natCast_atTop_atTop)
    (fun n => (hg n).cube (z n)) (fun n => ⟨(hg n).size,(hg n).width _⟩)
    (expanding_of_tests hb d hr₀.tendsto_atTop ?_) ?_ hz
  · intro n
    change (a n).m.probes _ = _
    rw [hp]
    rfl
  intro ρ hρ hj
  have hrr := hr₀.tendsto_atTop.comp hρ.tendsto_atTop
  have hs : Spot.Sampled (A ∘ ρ) ha l E (c ∘ ρ) := by
    refine ⟨small,?_⟩
    intro i j ε hε
    filter_upwards [hrr.eventually (eventually_ge_atTop i),hrr.eventually (eventually_ge_atTop j),
      hj.eventually (eventually_ge_atTop (j+1)),
      hrr.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε))]
      with n hi hj hu hv
    exact max_le_iff.mp ((he (ρ n) i hi j hj hu).trans (add_le_add_left hv _))
  exact hs.tests (fun n => hc (ρ n)) id strictMono_id hj

end Row
end Critical.Shield.Alarm.Selection

