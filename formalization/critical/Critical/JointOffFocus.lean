import Critical.JointOffApprox
import Critical.AlarmMassSmooth
import Critical.AlarmCloudPaths

/-! The two exclusions used in the compactness argument can be made
smaller than a prescribed ball price. This costs a larger clipping
threshold and a larger fixed occupancy bound. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B H : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {γ : ℕ → ℝ} {A E : ℕ → Set (Space Ω)}

def Clipping (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (H B : ℝ) : Prop :=
  ∃ T : ℝ, ∀ i : Cutoff, T ≤ i.length → i.strength ≤ 2*Real.pi →
    (supply P).real (changed φ (Seed.copy W 0) B i) ≤ Real.exp (-(H+1)*i.length)

theorem clipping (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hH : 0 ≤ H) : ∀ᶠ B in atTop, Clipping W φ H B := by
  obtain ⟨B₀,h₀,N₀,h⟩ := Seed.rare φ (Seed.copy W 0) (show 0 < H + 1 by linarith)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  refine ⟨N₀,?_⟩
  intro i hi hs
  have hc : changed φ (Seed.copy W 0) B i ⊆ changed φ (Seed.copy W 0) B₀ i := by
    intro x hx hxe
    apply hx
    refine (clampedPotential_eq_iff (h₀.le.trans hB) _).mpr ?_
    intro z
    exact ((clampedPotential_eq_iff h₀.le _).mp hxe z).trans
      (div_le_div_of_nonneg_right hB (sq_nonneg _))
  exact (measureReal_mono hc).trans (h i hi hs)

theorem Clipping.cheap (hc : Clipping W φ H B) (hl : Tendsto (Alarm.length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B) :
    Cheap (supply P) (Alarm.length v) H (fun n => changed φ (Seed.copy W 0) B (v n).p.i) := by
  obtain ⟨T,ht⟩ := hc
  have h₂ : Tendsto (fun n => coefficient (a.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hu : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hu.tendsto _).comp a.near).const_mul (2*Real.pi^2))
  refine ⟨H+1,by linarith,?_⟩
  filter_upwards [hl.eventually (eventually_ge_atTop T),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn ha
  exact ht _ hn (Visit.Retained.strength_bound (hr n) (le_of_lt ha) (a.clock n))

theorem Occupied.focused (h : Occupied (supply P) (Alarm.length v) γ H A E)
    (hH : 0 ≤ H) (a : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hs : ∀ n, (v n).Trusted) (hc : Clipping W φ H B) (hp : m.Profiles)
    {X : ℕ → Space Ω → ℕ → ℝ} (hx : Exterior (supply P) (Alarm.length v) H A X)
    (F : ℕ → EuclideanRealL2) {bad : ℕ → ℕ → Set (Space Ω)}
    (hb : ∀ k, Cheap (supply P) (Alarm.length v) H (bad k)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Space Ω),
      Along F X bad ρ ω 0 ∧ Focus hr ρ ω ∧ ∀ n, ω n ∈ E (ρ n) := by
  obtain ⟨K,hK,y,hy⟩ := few W φ hp h.length hr hs (H+1)
  let f (p : ℕ × ℕ) := if p.1 = 0 then bad p.2 else if p.1 = 1 then
    fun n => changed φ (Seed.copy W 0) B (v n).p.i else y.bad p.2
  have hh (j : ℕ) : Cheap (supply P) (Alarm.length v) H (f (Nat.unpair j)) := by
    unfold f
    split
    · exact hb _
    split
    · exact hc.cheap h.length a hr
    obtain ⟨b,hb',ht⟩ := y.negligible (Nat.unpair j).2
    refine ⟨b,lt_trans (by unfold rate; linarith only [hH]) hb',?_⟩
    filter_upwards [ht] with n hn
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  obtain ⟨ρ,ω,ha,he⟩ := h.along hx F hh
  have hav (i j : ℕ) : ∀ᶠ n in atTop, ω n ∉ f (i,j) (ρ n) := by
    simpa only [Nat.unpair_pair] using ha.avoid (Nat.pair i j)
  refine ⟨ρ,ω,⟨ha.mono,ha.size,ha.limit,fun j => hav 0 j⟩,⟨hav 1 0,K,hK,?_⟩,he⟩
  intro d
  have hv : ∀ᶠ n in atTop, ω n ∉ y.bad d (ρ n) := hav 2 d
  filter_upwards [hv] with n hn
  rw [hy] at hn
  exact fun j hj => le_of_not_gt fun hu => hn ⟨j,hj,hu⟩

end Critical.Shield.Alarm.OffBall

