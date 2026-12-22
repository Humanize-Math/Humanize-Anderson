import Critical.RadialInitial
import Critical.PathTerminal
import Critical.ContactTerminal

/-! The fixed terminal mass width is adequate for the original cutoff.
All test and insertion parameters are chosen before the cutoff. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialCutoffFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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


local notation "μ₀" => (law P : Measure (Space Ω))



namespace Vary
open MeanPath Shooting

theorem starting (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (u : ℝ) :
    ∀ᶠ B in atTop, ∀ (q : Plan β),
      ∀ᶠ i in Cutoff.approach u, Start φ (Seed.copy W 0) q.setup (2+1) B i.length i := by
  obtain ⟨B₀,_,h⟩ := start_large (β := β) φ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro q
  obtain ⟨T,ht⟩ := h B hB q.setup (2+1) (by norm_num)
  filter_upwards [Cutoff.length_tendsto.eventually (eventually_ge_atTop T),
    Trajectory.Chart.terminal_corridor] with i hi hc
  exact ht _ hi i le_rfl (by linarith only [i.length_pos]) hc.strength

theorem interval_width (b : MassBox φ) (u : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ c ∈ points (b.ends i), |c| ≤ 2*Real.exp (2*i.length) := by
  have ht := (Cutoff.variance_zero (u := u)).const_mul b.M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with i hi
  intro c hc
  have hh : |c-1| ≤ b.offset i := by
    change 1-b.offset i ≤ c ∧ c ≤ 1+b.offset i at hc
    rw [abs_le]
    constructor <;> linarith only [hc.1,hc.2]
  have hs := hh.trans (div_le_div_of_nonneg_right hi (sq_nonneg i.ε))
  rw [Seed.inv_sq] at hs
  have ha := abs_add_le (c-1) 1
  rw [sub_add_cancel,abs_one] at ha
  linarith only [hs,ha,Real.add_one_le_exp (2*i.length),i.length_pos]

theorem physical_launch {u : ℝ} (hd : β ≤ 10*q.δ)
    (hs : ∀ᶠ i in Cutoff.approach u, Start φ (Seed.copy W 0) q.setup (2+1) B i.length i)
    (hb : 0 < B) (d : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hT : TalentiSharpSobolev4) (h : PeelControl W φ q m 2 B J rates e)
    (hmean : PrefixMode W φ q m 2 B J K rates)
    (b : MassBox φ) (hclip : b.clip = B) (htime : ∀ i, b.time i = micro (2+1) B i)
    (hJ : b.M < J) (hR : 100*(radialPrice m P rates+1) < b.B)
    (hA : 4*b.B ≤ rates.height φ β J) :
    ∀ᶠ i in Cutoff.approach u, ∃ t : Launch W i b, t.Measured m 2 B J (rates.height φ β J) := by
  have hr := radial_bound (by norm_num) hb d hh hk hk' hT h hmean
  have hβ := q.setup.beta
  filter_upwards [hs,interval_width b u,Trajectory.Chart.terminal_corridor,
    Seed.defect (by positivity : 0 < 2*β/1000),
    Cutoff.length_tendsto.eventually (fits q.setup m.width.B),
    Cutoff.length_tendsto.eventually hr] with i hi hu hc hx ht hv
  obtain ⟨r⟩ := hi.grid_exists
  let p := Trajectory.Chart.terminal i 0 hc
    (by rw [abs_zero]; positivity)
  have hp : Principal p.kinetic := free_principal
  exact launch W φ q m p r hi (ht _ le_rfl) hp hd b hclip (htime i)
    rfl hx hu hJ hA (fun a ha hrec => hv a ha hrec _ hR)

end Vary
end Critical.Shield.Method
