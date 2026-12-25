/**
 * Kayo brand mark — an architectural turnstile K whose split arms frame a
 * verified 4-facet prism ("Knocking Out Obligations" across 4 sibling targets).
 * Used in the header (Logo.astro), landing page, and social OG cards (og/_card.ts).
 */
export const logo = {
  width: 64,
  height: 64,
  paths: [
    // Turnstile spine — single source of truth
    "M9 9 H20 V55 H9 Z",
    // Upper transition arm — cleanly knocked out from spine and lower arm
    "M37 9 H50 L33 30.5 H23 V26.5 L37 9 Z",
    // Lower transition arm — mirrors upper arm across the horizontal obligation cut
    "M23 33.5 H33 L50 55 H37 L23 37.5 V33.5 Z",
    // Verified 4-facet prism node
    "M49 26 L55 32 L49 38 L43 32 Z",
  ],
};
