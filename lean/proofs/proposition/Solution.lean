-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Arith.Additive.NarayanCatenarySpectrumMembership

open D5.S3.Arith.Additive.NarayanCatenarySpectrumMembership in
theorem wishpool_solution : wishpool_target_prop := by
  intro a h d k hd hcop hk hka hh
  have hmem := (result a h d k hd hcop hk hka hh).2.2.2
  simpa only [NarayanCatenary.ceilParameter, NarayanCatenary.generators,
    NarayanCatenary.catenarySpectrum, NarayanCatenary.Chain, NarayanCatenary.distance,
    NarayanCatenary.Z, ceilParameter, generators, catenarySpectrum, Chain, distance,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.Z] using hmem
